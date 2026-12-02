// The elaborator of the body language to the business-language core (docs/business-language.md, sections 3 and 9):
// typed function ASTs (src/core/function.js) become core terms as JSON, which the Lean core checks into intrinsically
// typed terms and evaluates (fn.run, formal/Exegra/Fn). The elaborator is untrusted: an ill-typed term is refused by
// Lean, and what each lowering means is checked by running every example through both evaluators.
//
// A form outside the core (format of a number or with {:?} or {:json}, parseTime, eval, check, print and bytes)
// refuses the function, and every function that calls it, with the reason.
//
// Functions are second class in the core: a function parameter, a lambda or a let-bound function lives in the
// function context (Φ) apart from the data variables, and is passed (fvar, lam), bound (letFn) or applied (app).

import { analyzeFunctions, callees, resolvedExample, runFunction, selfRecursion, join, JSON_KINDS, narrowedType } from './function.js';
import { decodeValue, encodeTyped, primName, isIntType, isNumberType, typeText, UnionValue, FnEvalError, RESULT_TYPE, UNIT, ok, errOf } from './function-value.js';
import { INT_RANGES } from './expr.js';
import { call as leanCall, initLean } from './lean.js';

/** @typedef {import('./function-value.js').FnType} FnType */
/** @typedef {import('./function-syntax.js').FnAst} FnAst */
/** @typedef {import('./types.js').Model} Model */
/** @typedef {any} Term a core term as JSON (formal/Exegra/Fn/Check.lean) */
/** @typedef {{t: Term, ty: FnType, lit?: number}} El a term with the surface type its core type comes from */
/** @typedef {{names: string[], tys: FnType[], fnames: string[], ftys: any[], kind: Record<string, 'd'|'f'>}} Scope innermost binder last; fnames the function variables */

/** @type {FnType} */ const BOOL = { k: 'prim', name: 'bool' };
/** @type {FnType} */ const STRING = { k: 'prim', name: 'string' };
/** @type {FnType} */ const NUMBER = { k: 'prim', name: 'number' };
/** @type {FnType} */ const U64 = { k: 'prim', name: 'u64' };
/** @type {FnType} */ const I64 = { k: 'prim', name: 'i64' };
/** @type {FnType} */ const TIMESTAMP = { k: 'prim', name: 'timestamp' };
/** @type {FnType} */ const UNIT_T = { k: 'prim', name: 'unit' };
/** @type {FnType} */ const NEVER = { k: 'never' };
/** @type {FnType} */ const JSON_T = { k: 'prim', name: 'json' };

/** A form the core does not have. */
export class Refusal extends Error {
  /** @param {string} message */
  constructor(message) {
    super(message);
    this.name = 'Refusal';
  }
}

/** @param {{type: FnType, optional: boolean}} f @returns {FnType} */
const fieldType = (f) => (f.optional && f.type.k !== 'option' ? { k: 'option', of: f.type } : f.type);
/** @param {FnType} t @returns {readonly [number, number]} */
const range = (t) => INT_RANGES[/** @type {string} */ (primName(t))];
const isStringClass = (/** @type {FnType} */ t) => ['string', 'uuid'].includes(primName(t) ?? '');

/** The declared types of a program and the core type of each surface type. */
export class TypeTable {
  constructor() {
    /** @type {any[]} */ this.types = [];
    /** @type {Map<string, number>} */ this.ids = new Map();
  }

  /** @param {string} key @param {() => any} build */
  named(key, build) {
    let i = this.ids.get(key);
    if (i === undefined) {
      i = this.types.length;
      this.types.push(null);
      this.ids.set(key, i);
      this.types[i] = build();
    }
    return { named: i };
  }

  /** @param {FnType} t @returns {any} */
  core(t) {
    switch (t.k) {
      case 'prim': case 'alias': {
        const n = /** @type {string} */ (primName(t));
        if (n === 'bool') return 'bool';
        if (n === 'unit') return 'unit';
        if (n === 'string' || n === 'uuid') return 'str';
        if (n === 'json') return 'json';
        if (Object.hasOwn(INT_RANGES, n)) return { int: INT_RANGES[n] };
        if (isNumberType(t)) return 'num';
        throw new Refusal(`the type ${n} is outside the core`);
      }
      case 'enum': return this.named(`enum:${t.id}`, () => ({ sum: t.values.map((v) => [v, { record: [] }]) }));
      case 'struct':
        // A union value narrowed to a variant by is is the variant's payload record.
        if (t.narrowed) {
          const v = t.narrowed.union.variants.find((/** @type {any} */ x) => x.name === t.narrowed?.variant);
          return { record: t.fields.map((f) => [v?.newtype && t.fields.length === 1 ? '' : f.name, this.core(fieldType(f))]) };
        }
        return this.named(`struct:${t.id}`, () => ({ record: t.fields.map((f) => [f.name, this.core(fieldType(f))]) }));
      // A newtype variant's one field is named "" in the core, which tells the JSON form (formal/Exegra/Fn/JsonV.lean).
      case 'union': return this.named(`union:${t.id}`, () => ({ sum: t.variants.map((v) => [v.name, { record: v.fields.map((f) => [v.newtype && v.fields.length === 1 ? '' : f.name, this.core(fieldType(f))]) }]) }));
      case 'fn': throw new Refusal(`a function value where data is expected (${typeText(t)})`);
      case 'list': return { list: this.core(t.of) };
      case 'option': return { option: this.core(t.of) };
      case 'map': return { map: [this.core(t.key), this.core(t.value)] };
      case 'result': return { result: [this.core(t.ok), this.core(t.err)] };
      default: throw new Refusal(`a value of type ${typeText(t)} has no core type`);
    }
  }

  /** @param {FnType} a @param {FnType} b */
  same(a, b) { return JSON.stringify(this.core(a)) === JSON.stringify(this.core(b)); }
}

/** A JavaScript number as the exact rational of its shortest decimal text: "n" or "n/d". @param {number} x */
export function ratText(x) {
  if (!Number.isFinite(x)) throw new Refusal(`${x} is not a number of the core`);
  const m = /^(-?)(\d+)(?:\.(\d+))?(?:e([+-]\d+))?$/.exec(String(x));
  if (!m) throw new Refusal(`cannot read ${x}`);
  const frac = m[3] ?? '';
  const exp = Number(m[4] ?? 0) - frac.length;
  let num = BigInt(m[2] + frac) * (exp > 0 ? 10n ** BigInt(exp) : 1n);
  let den = exp < 0 ? 10n ** BigInt(-exp) : 1n;
  const gcd = (/** @type {bigint} */ a, /** @type {bigint} */ b) => { while (b) [a, b] = [b, a % b]; return a; };
  const g = gcd(num, den) || 1n;
  num /= g; den /= g;
  const sign = m[1] && num !== 0n ? '-' : '';
  return den === 1n ? `${sign}${num}` : `${sign}${num}/${den}`;
}

/** Terms whose type Lean infers; any other term in an inferring position is annotated. */
const INFERS = new Set(['var', 'unit', 'bool', 'num', 'str', 'ann', 'prim', 'proj', 'unroll', 'call', 'self', 'app', 'map', 'filter', 'sortBy']);

/** A function type in the core's form. @param {TypeTable} tt @param {any} t */
const coreFn = (tt, t) => ({ fn: [t.params.map((/** @type {FnType} */ x) => tt.core(x)), tt.core(t.ret)] });

/**
 * Elaborate the body (with its lets) of one function.
 * @param {TypeTable} tt @param {any} sig @param {Map<string, any>} sigs @param {Map<string, number>} index
 * @returns {Term}
 */
function elaborateBody(tt, sig, sigs, index) {
  const me = sig.fn.id;
  /** @param {El} r */
  const inferable = (r) => (INFERS.has(r.t[0]) ? r.t : ['ann', tt.core(r.ty), r.t]);
  /** @param {Scope} sc @param {string} name @param {FnType} ty @returns {Scope} */
  const push = (sc, name, ty) => ({ ...sc, names: [...sc.names, name], tys: [...sc.tys, ty], kind: { ...sc.kind, [name]: 'd' } });
  /** Bind a function variable. @param {Scope} sc @param {string} name @param {any} ty @returns {Scope} */
  const fpush = (sc, name, ty) => ({ ...sc, fnames: [...sc.fnames, name], ftys: [...sc.ftys, ty], kind: { ...sc.kind, [name]: 'f' } });
  /** @param {Scope} sc @param {string} name */
  const varOf = (sc, name) => {
    if (sc.kind[name] === 'f') throw new Refusal(`the function "${name}" where a value is expected`);
    const i = sc.names.lastIndexOf(name);
    if (i < 0) throw new Refusal(`"${name}" is not bound`);
    return { t: ['var', sc.names.length - 1 - i], ty: sc.tys[i] };
  };
  /** A function variable's index and type. @param {Scope} sc @param {string} name */
  const fvarOf = (sc, name) => {
    const i = sc.fnames.lastIndexOf(name);
    if (i < 0 || sc.kind[name] !== 'f') throw new Refusal(`"${name}" is not a function`);
    return { i: sc.fnames.length - 1 - i, ty: sc.ftys[i] };
  };
  /**
   * A function value in the core: a lambda, or a function variable whose core type is the one expected.
   * @param {FnAst} a @param {Scope} sc @param {any} [want] the surface function type expected
   */
  const farg = (a, sc, want) => {
    if (a.t === 'lambda') {
      const lt = /** @type {any} */ (a.ty);
      let s = sc;
      for (let i = a.params.length - 1; i >= 0; i--) s = push(s, a.params[i].name, lt.params[i]);
      return ['lam', lt.params.map((/** @type {FnType} */ x) => tt.core(x)), tt.core(lt.ret), el(a.body, s, lt.ret).t];
    }
    if (a.t === 'ref' && a.path.length === 1) {
      const f = fvarOf(sc, a.path[0]);
      if (want && JSON.stringify(coreFn(tt, f.ty)) !== JSON.stringify(coreFn(tt, want))) throw new Refusal(`the function "${a.path[0]}" is ${typeText(f.ty)} where ${typeText(want)} is expected; pass a lambda`);
      return ['fvar', f.i];
    }
    throw new Refusal('a function value that is neither a lambda nor the name of one');
  };
  /**
   * Lower a test of the value of the plain name `name` (of type st) for one variant: thenF elaborates the branch
   * where it holds, with the name bound to what it then is, elseF the others (in a scope of one more binder).
   * @param {{name: string, st: FnType, variant: string}} nw @param {Scope} sc
   * @param {(sc: Scope) => Term} thenF @param {(sc: Scope) => Term} elseF @returns {Term}
   */
  const narrowCase = (nw, sc, thenF, elseF) => {
    const st = nw.st;
    const x = inferable(varOf(sc, nw.name));
    const ty = /** @type {FnType} */ (narrowedType(st, nw.variant));
    if (st.k === 'option') return ['optCase', x, elseF(sc), thenF(push(sc, nw.name, ty))];
    if (st.k === 'result') {
      return nw.variant === 'Ok' ? ['resCase', x, thenF(push(sc, nw.name, ty)), elseF(push(sc, '#', st.err))] : ['resCase', x, elseF(push(sc, '#', st.ok)), thenF(push(sc, nw.name, ty))];
    }
    const names = st.k === 'union' ? st.variants.map((v) => v.name) : JSON_KINDS.map(([k]) => k);
    const alts = names.map((v) => (v === nw.variant ? thenF(push(sc, nw.name, ty)) : elseF(push(sc, '#', NEVER))));
    return ['case', st.k === 'union' ? ['unroll', x] : ['prim', ['jsonView'], [x]], alts];
  };
  /** The value of each case of a value of type st, as a case on it: alt(name, payloadType, scope) for each. */
  const caseOn = (/** @type {El} */ s, /** @type {Scope} */ sc, /** @type {(name: string, sc: Scope, payload: FnType) => Term} */ alt) => {
    const st = s.ty;
    if (st.k === 'option') return ['optCase', inferable(s), alt('None', sc, NEVER), alt('Some', push(sc, '#', st.of), st.of)];
    if (st.k === 'result') return ['resCase', inferable(s), alt('Ok', push(sc, '#', st.ok), st.ok), alt('Err', push(sc, '#', st.err), st.err)];
    if (primName(st) === 'json') return ['case', ['prim', ['jsonView'], [s.t]], JSON_KINDS.map(([k, kt]) => alt(k, push(sc, '#', kt ?? UNIT_T), kt ?? UNIT_T))];
    const names = st.k === 'union' ? st.variants.map((v) => v.name) : st.k === 'enum' ? st.values : [];
    if (!names.length) throw new Refusal(`a case of ${typeText(st)}`);
    return ['case', ['unroll', inferable(s)], names.map((v) => alt(v, push(sc, '#', NEVER), NEVER))];
  };

  /** Convert a term to a type the surface typing lets it stand for. @param {El} r @param {FnType} want @returns {Term} */
  const coerce = (r, want) => {
    if (r.ty.k === 'never') return r.t;
    if (r.lit !== undefined && isIntType(want)) {
      const [lo, hi] = range(want);
      if (Number.isInteger(r.lit) && r.lit >= lo && r.lit <= hi) return ['int', r.lit];
    }
    const nw = r.ty.k === 'struct' ? r.ty.narrowed : undefined;
    if (nw && want.k === 'union') return ['roll', ['mk', nw.union.variants.findIndex((/** @type {any} */ v) => v.name === nw.variant), r.t]];
    if (tt.same(r.ty, want)) return r.t;
    if (want.k === 'option') {
      if (r.ty.k !== 'option') return ['some', coerce(r, want.of)];
      return ['optCase', inferable(r), ['none'], ['some', coerce({ t: ['var', 0], ty: r.ty.of }, want.of)]];
    }
    if (isNumberType(r.ty) && isNumberType(want)) {
      const fi = isIntType(r.ty), ti = isIntType(want);
      if (fi && ti) return ['prim', ['intCast', ...range(r.ty), ...range(want)], [r.t]];
      if (fi) return ['prim', ['intToNum', ...range(r.ty)], [r.t]];
      if (ti) return ['prim', ['numToInt', ...range(want)], [r.t]];
    }
    if (r.ty.k === 'list' && want.k === 'list') {
      const item = coerce({ t: ['var', 0], ty: r.ty.of }, want.of);
      return ['prim', ['reverse', tt.core(want.of)], [['fold', inferable(r), ['nil'], ['cons', item, ['var', 1]]]]];
    }
    throw new Refusal(`no conversion from ${typeText(r.ty)} to ${typeText(want)}`);
  };

  /** @param {FnAst} n @param {Scope} sc @param {FnType} [want] @returns {El} */
  const el = (n, sc, want) => {
    const r = el0(n, sc, want);
    return want ? { t: coerce(r, want), ty: want } : r;
  };
  /** @param {El} r @param {string} name @returns {El} */
  const project = (r, name) => {
    if (r.ty.k !== 'struct') throw new Refusal(`.${name} of ${typeText(r.ty)}`);
    const i = r.ty.fields.findIndex((f) => f.name === name);
    return { t: ['proj', r.ty.narrowed ? inferable(r) : ['unroll', inferable(r)], i], ty: fieldType(r.ty.fields[i]) };
  };
  /** A struct, or a variant of a union, from its fields in declaration order. */
  const record = (/** @type {{name: string, type: FnType, optional: boolean}[]} */ declared, /** @type {{name: string, e: FnAst}[]} */ given, /** @type {Scope} */ sc) =>
    ['record', declared.map((f) => {
      const g = given.find((x) => x.name === f.name);
      return g ? el(g.e, sc, fieldType(f)).t : ['none'];
    })];
  /** @param {FnType} t @param {string} name */
  const variantIndex = (t, name) => {
    if (t.k !== 'union') throw new Refusal(`${typeText(t)} is not a union`);
    return t.variants.findIndex((v) => v.name === name);
  };
  /** A value as text for a {} placeholder of format. @param {El} r @returns {Term} */
  const shown = (r) => {
    if (isStringClass(r.ty)) return r.t;
    if (isIntType(r.ty)) return ['prim', ['showInt', ...range(r.ty)], [r.t]];
    if (primName(r.ty) === 'bool') return ['prim', ['showBool'], [r.t]];
    if (r.ty.k === 'enum') {
      const named = tt.core(r.ty).named;
      return ['prim', ['variantName', tt.types[named].sum], [['unroll', inferable(r)]]];
    }
    throw new Refusal(`format writes ${typeText(r.ty)} with {}, which the core does not show (EX-48)`);
  };
  /** Bind the fields a pattern names on top of the payload record bound at the top of sc. */
  const bindFields = (/** @type {Scope} */ sc0, /** @type {[number, string][]} */ binds, /** @type {FnType[]} */ types, /** @type {FnAst} */ body, /** @type {FnType} */ target) => {
    let sc = sc0;
    const pAt = sc.names.length - 1;
    /** @type {Term[]} */
    const lets = [];
    binds.forEach(([fi, name], k) => {
      lets.push(['proj', ['var', sc.names.length - 1 - pAt], fi]);
      sc = push(sc, name, types[k]);
    });
    let t = el(body, sc, target).t;
    for (let i = lets.length - 1; i >= 0; i--) t = ['let', lets[i], t];
    return t;
  };

  /** @param {FnAst} n @param {Scope} sc @param {FnType} [want] @returns {El} */
  const el0 = (n, sc, want) => {
    switch (n.t) {
      case 'lit':
        if (n.v === null) {
          if (want && primName(want) === 'json') return { t: ['prim', ['jsonOf'], [['mk', 0, ['unit']]]], ty: JSON_T };
          if (want?.k !== 'option') throw new Refusal(`null where ${want ? typeText(want) : 'no option'} is expected`);
          return { t: ['none'], ty: want };
        }
        if (typeof n.v === 'boolean') return { t: ['bool', n.v], ty: BOOL };
        if (typeof n.v === 'string') return { t: ['str', n.v], ty: STRING };
        return { t: ['num', ratText(n.v)], ty: NUMBER, lit: n.v };
      case 'unit': return { t: ['unit'], ty: UNIT_T };
      case 'ref': {
        if (n.res === 'enum') return { t: ['roll', ['mk', n.ty.values.indexOf(n.path[1]), ['record', []]]], ty: n.ty };
        if (n.res === 'unit') return { t: ['roll', ['mk', variantIndex(n.ty, n.path[1]), ['record', []]]], ty: n.ty };
        let r = varOf(sc, n.path[0]);
        for (const f of n.path.slice(1)) r = project(r, f);
        return r;
      }
      case 'field': return project(el(n.a, sc), n.name);
      case 'un': {
        if (n.op === '!') return { t: ['prim', ['not'], [el(n.a, sc, BOOL).t]], ty: BOOL };
        const a = el(n.a, sc);
        if (isIntType(n.ty)) return { t: ['prim', ['neg', ...range(n.ty)], [coerce(a, n.ty)]], ty: n.ty };
        return { t: ['prim', ['numArith', 'sub'], [['num', '0'], coerce(a, NUMBER)]], ty: NUMBER };
      }
      case 'bin': return binary(n, sc);
      case 'if': {
        const target = want ?? n.ty;
        if (n.narrow) return { t: narrowCase(n.narrow, sc, (s) => el(n.a, s, target).t, (s) => el(n.b, s, target).t), ty: target };
        return { t: ['if', el(n.c, sc, BOOL).t, el(n.a, sc, target).t, el(n.b, sc, target).t], ty: target };
      }
      case 'is': {
        const s = el(n.e, sc);
        return { t: caseOn(s, sc, (name) => ['bool', name === n.name]), ty: BOOL };
      }
      case 'lambda': throw new Refusal('a lambda where no function is passed');
      case 'let': {
        if (n.value.ty?.k === 'fn') {
          const b = el(n.body, fpush(sc, n.name, n.value.ty), want);
          return { t: ['letFn', farg(n.value, sc), b.t], ty: b.ty };
        }
        const v = el(n.value, sc);
        const b = el(n.body, push(sc, n.name, v.ty), want);
        return { t: ['let', inferable(v), b.t], ty: b.ty };
      }
      case 'match': return match(n, sc, want ?? n.ty);
      case 'list': {
        const target = want ?? n.ty;
        if (target.k !== 'list') throw new Refusal('a list literal where no list is expected');
        /** @type {Term} */
        let t = ['nil'];
        for (let i = n.items.length - 1; i >= 0; i--) t = ['cons', el(n.items[i], sc, target.of).t, t];
        return { t, ty: target };
      }
      case 'emptymap': {
        const target = want ?? n.ty;
        if (target.k !== 'map') throw new Refusal('{} where no map is expected');
        return { t: ['prim', ['mapEmpty', tt.core(target.key), tt.core(target.value)], []], ty: target };
      }
      case 'ctor': {
        const t = n.ty;
        if (n.path.length === 1) return { t: ['roll', record(t.fields, n.fields, sc)], ty: t };
        const vi = variantIndex(t, n.path[1]);
        return { t: ['roll', ['mk', vi, record(t.variants[vi].fields, n.fields, sc)]], ty: t };
      }
      case 'newtype': {
        const t = n.ty;
        const vi = variantIndex(t, n.path[1]);
        return { t: ['roll', ['mk', vi, ['record', [el(n.arg, sc, fieldType(t.variants[vi].fields[0])).t]]]], ty: t };
      }
      case 'call': {
        const callee = sigs.get(n.fn);
        /** @type {Term[]} */ const args = [];
        /** @type {Term[]} */ const fargs = [];
        n.args.forEach((a, i) => {
          const pt = callee.params[i].type;
          if (pt.k === 'fn') fargs.push(farg(a, sc, pt));
          else args.push(el(a, sc, pt).t);
        });
        /** @type {FnType} */
        const ty = callee.errors ? { k: 'result', ok: callee.returns, err: callee.errors } : callee.returns;
        if (n.fn === me) return { t: ['self', args, fargs], ty };
        const f = index.get(n.fn);
        if (f === undefined) throw new Refusal(`it calls "${n.fn}", which is refused`);
        return { t: ['call', f, args, fargs], ty };
      }
      case 'try': {
        const r = el(n.e, sc);
        if (r.ty.k !== 'result') throw new Refusal('try of a value that is not a result');
        const target = want ?? r.ty.ok;
        return { t: ['resCase', inferable(r), coerce({ t: ['var', 0], ty: r.ty.ok }, target), ['fail', ['var', 0]]], ty: target };
      }
      case 'builtin': return builtin(n, sc, want);
    }
    throw new Refusal('a malformed expression');
  };

  /** @param {Extract<FnAst, {t: 'bin'}>} n @param {Scope} sc @returns {El} */
  const binary = (n, sc) => {
    const op = n.op;
    if (op === '&&' && n.narrow) return { t: narrowCase(n.narrow, sc, (s) => el(n.b, s, BOOL).t, () => ['bool', false]), ty: BOOL };
    if (op === '&&') return { t: ['if', el(n.a, sc, BOOL).t, el(n.b, sc, BOOL).t, ['bool', false]], ty: BOOL };
    if (op === '||') return { t: ['if', el(n.a, sc, BOOL).t, ['bool', true], el(n.b, sc, BOOL).t], ty: BOOL };
    if (op === '=>') return { t: ['if', el(n.a, sc, BOOL).t, el(n.b, sc, BOOL).t, ['bool', true]], ty: BOOL };
    if (op === '==' || op === '!=') {
      const open = (/** @type {FnAst} */ x) => (x.t === 'lit' && x.v === null) || (x.t === 'list' && x.items.length === 0) || x.t === 'emptymap';
      const ea = open(n.a) ? undefined : el(n.a, sc), eb = open(n.b) ? undefined : el(n.b, sc);
      const at = ea?.ty ?? n.a.ty, bt = eb?.ty ?? n.b.ty;
      const j = isNumberType(at) && isNumberType(bt) ? NUMBER : join(at, bt);
      if (!j) throw new Refusal(`== of ${typeText(at)} and ${typeText(bt)}`);
      const side = (/** @type {El|undefined} */ e, /** @type {FnAst} */ x) => (e ? coerce(e, j) : el(x, sc, j).t);
      const eq = ['prim', ['eq', tt.core(j)], [side(ea, n.a), side(eb, n.b)]];
      return { t: op === '==' ? eq : ['prim', ['not'], [eq]], ty: BOOL };
    }
    const a = el(n.a, sc), b = el(n.b, sc);
    const CMP = /** @type {Record<string, string>} */ ({ '<': 'lt', '<=': 'le', '>': 'gt', '>=': 'ge' });
    if (CMP[op]) return { t: ['prim', ['cmp', CMP[op], 'num'], [coerce(a, NUMBER), coerce(b, NUMBER)]], ty: BOOL };
    if (op === '+' && isStringClass(n.ty)) return { t: ['prim', ['strConcat'], [coerce(a, STRING), coerce(b, STRING)]], ty: STRING };
    const aop = /** @type {Record<string, string>} */ ({ '+': 'add', '-': 'sub', '*': 'mul', '/': 'div', '%': 'mod' })[op];
    if (!aop) throw new Refusal(`the operator ${op}`);
    const R = /** @type {FnType} */ (n.ty);
    const numeric = ['prim', ['numArith', aop], [coerce(a, NUMBER), coerce(b, NUMBER)]];
    if (!isIntType(R)) return { t: numeric, ty: NUMBER };
    const [lo, hi] = range(R);
    // Operands of the result's own integer type use the checked integer arithmetic; mixed ones compute exactly
    // and check the result, as the JavaScript evaluator computes in doubles and then checks.
    const fits = (/** @type {El} */ r) => (isIntType(r.ty) && tt.same(r.ty, R)) || (r.lit !== undefined && Number.isInteger(r.lit) && r.lit >= lo && r.lit <= hi);
    if ((fits(a) && fits(b)) || op === '/') return { t: ['prim', ['arith', aop, lo, hi], [coerce(a, R), coerce(b, R)]], ty: R };
    return { t: ['prim', ['numToInt', lo, hi], [numeric]], ty: R };
  };

  /** @param {Extract<FnAst, {t: 'match'}>} n @param {Scope} sc @param {FnType} target @returns {El} */
  const match = (n, sc, target) => {
    const s = el(n.e, sc);
    const st = s.ty;
    /** @param {string} name */
    const armFor = (name) => {
      const arm = n.arms.find((a) => a.pat.k === 'wild' || a.pat.name === name);
      if (!arm) throw new Refusal(`no arm for ${name}`);
      return arm;
    };
    /** The one value a newtype-like case binds (Some, Ok, Err), under a binder pushed by the eliminator. */
    const single = (/** @type {string} */ name, /** @type {string} */ field, /** @type {FnType} */ ty) => {
      const arm = armFor(name);
      const pat = arm.pat;
      const bind = pat.k === 'wild' ? '_' : pat.bind ?? pat.fields?.find((f) => f.field === field)?.bind ?? '_';
      return el(arm.body, push(sc, bind === '_' ? '#' : bind, ty), target).t;
    };
    if (st.k === 'option') {
      const none = el(armFor('None').body, sc, target).t;
      return { t: ['optCase', inferable(s), none, single('Some', 'value', st.of)], ty: target };
    }
    if (st.k === 'result') return { t: ['resCase', inferable(s), single('Ok', 'value', st.ok), single('Err', 'error', st.err)], ty: target };
    if (primName(st) === 'json') {
      const alts = JSON_KINDS.map(([name, kt]) => {
        const arm = armFor(name);
        const pat = arm.pat;
        const bind = pat.k === 'wild' ? '_' : pat.bind ?? pat.fields?.find((f) => f.field === 'value')?.bind ?? '_';
        return el(arm.body, push(sc, bind === '_' ? '#' : bind, kt ?? UNIT_T), target).t;
      });
      return { t: ['case', ['prim', ['jsonView'], [s.t]], alts], ty: target };
    }
    /** @type {{name: string, fields: {name: string, type: FnType, optional: boolean}[]}[]} */
    const variants = st.k === 'union' ? st.variants : st.k === 'enum' ? st.values.map((v) => ({ name: v, fields: [] })) : [];
    if (!variants.length) throw new Refusal(`match on ${typeText(st)}`);
    const alts = variants.map((v) => {
      const arm = armFor(v.name);
      const sc2 = push(sc, '#payload', NEVER);
      /** @type {[number, string][]} */
      const binds = [];
      if (arm.pat.k === 'variant') {
        if (arm.pat.bind !== undefined && arm.pat.bind !== '_') binds.push([0, arm.pat.bind]);
        for (const f of arm.pat.fields ?? []) if (f.bind !== '_') binds.push([v.fields.findIndex((x) => x.name === f.field), f.bind]);
      }
      return bindFields(sc2, binds, binds.map(([fi]) => fieldType(v.fields[fi])), arm.body, target);
    });
    return { t: ['case', ['unroll', inferable(s)], alts], ty: target };
  };

  /** @param {Extract<FnAst, {t: 'builtin'}>} n @param {Scope} sc @param {FnType} [want] @returns {El} */
  const builtin = (n, sc, want) => {
    const op = n.name;
    if (n.res === 'apply') {
      const f = fvarOf(sc, op);
      return { t: ['app', f.i, n.args.map((a, i) => el(a, sc, f.ty.params[i]).t)], ty: f.ty.ret };
    }
    if (!n.binder && ['map', 'filter', 'sortBy', 'find', 'any', 'all', 'fold'].includes(op)) {
      const src = el(n.args[0], sc);
      if (src.ty.k !== 'list') throw new Refusal(`${op} over ${typeText(src.ty)}`);
      const of = src.ty.of;
      const L = inferable(src);
      const ft = /** @type {any} */ (n.args[op === 'fold' ? 2 : 1].ty);
      if (op === 'map') return { t: ['map', farg(n.args[1], sc, ft), L], ty: { k: 'list', of: ft.ret } };
      if (op === 'filter') return { t: ['filter', farg(n.args[1], sc, ft), L], ty: src.ty };
      if (op === 'sortBy') return { t: ['sortBy', farg(n.args[1], sc, ft), L], ty: src.ty };
      if (op === 'fold') {
        const acc = /** @type {FnType} */ (n.ty);
        return { t: ['foldl', farg(n.args[2], sc, ft), L, el(n.args[1], sc, acc).t], ty: acc };
      }
      // find, any and all: the predicate bound once, then a fold that stops testing once decided.
      const sc1 = push(sc, '#list', src.ty);
      const P = farg(n.args[1], sc1, ft);
      const test = ['app', 0, [['var', 0]]];
      /** @type {Record<string, [Term, Term, FnType]>} */
      const folds = {
        any: [['bool', false], ['if', ['var', 1], ['bool', true], test], BOOL],
        all: [['bool', true], ['if', ['var', 1], test, ['bool', false]], BOOL],
        find: [['none'], ['optCase', ['var', 1], ['if', test, ['some', ['var', 0]], ['none']], ['var', 2]], { k: 'option', of }],
      };
      const [init, step, ty] = folds[op];
      return { t: ['let', L, ['letFn', P, ['fold', ['var', 0], init, step]]], ty };
    }
    if (n.binder) {
      const src = el(n.binder.src, sc);
      if (src.ty.k !== 'list') throw new Refusal(`${op} over ${typeText(src.ty)}`);
      const of = src.ty.of;
      const L = inferable(src);
      const A = tt.core(of);
      if (op === 'fold') {
        const target = want ?? n.ty;
        const acc = /** @type {{name: string, init: FnAst}} */ (n.acc);
        const init = el(acc.init, sc, target).t;
        const step = el(n.args[0], push(push(sc, acc.name, target), n.binder.name, of), target).t;
        return { t: ['fold', L, init, step], ty: target };
      }
      // The step sees the item at 0 and the accumulator at 1.
      const sc2 = push(push(sc, '#acc', NEVER), n.binder.name, of);
      const body = n.args[0];
      switch (op) {
        case 'map': {
          const r = el(body, sc2, want?.k === 'list' ? want.of : undefined);
          return { t: ['prim', ['reverse', tt.core(r.ty)], [['fold', L, ['nil'], ['cons', r.t, ['var', 1]]]]], ty: { k: 'list', of: r.ty } };
        }
        case 'filter': {
          const c = el(body, sc2, BOOL).t;
          return { t: ['prim', ['reverse', A], [['fold', L, ['nil'], ['if', c, ['cons', ['var', 0], ['var', 1]], ['var', 1]]]]], ty: src.ty };
        }
        case 'find': {
          const c = el(body, sc2, BOOL).t;
          // Once found, later items are not tested, as the JavaScript evaluator stops at the first.
          return { t: ['fold', L, ['none'], ['optCase', ['var', 1], ['if', c, ['some', ['var', 0]], ['none']], ['var', 2]]], ty: { k: 'option', of } };
        }
        case 'any': return { t: ['fold', L, ['bool', false], ['if', ['var', 1], ['bool', true], el(body, sc2, BOOL).t]], ty: BOOL };
        case 'all': return { t: ['fold', L, ['bool', true], ['if', ['var', 1], el(body, sc2, BOOL).t, ['bool', false]]], ty: BOOL };
        case 'sortBy': {
          const key = el(body, sc2);
          const K = tt.core(key.ty);
          const rec = { record: [['key', K], ['item', A]] };
          const keyed = ['prim', ['reverse', rec], [['fold', L, ['nil'], ['cons', ['record', [key.t, ['var', 0]]], ['var', 1]]]]];
          return { t: ['prim', ['sortByKey', K, A], [keyed]], ty: src.ty };
        }
      }
      throw new Refusal(`the operation ${op}`);
    }
    const arg = (/** @type {number} */ i, /** @type {FnType} */ t) => el(n.args[i], sc, t);
    switch (op) {
      case 'take': {
        const l = el(n.args[0], sc);
        if (l.ty.k !== 'list') throw new Refusal('take of a value that is not a list');
        return { t: ['prim', ['take', tt.core(l.ty.of)], [l.t, el(n.args[1], sc, NUMBER).t]], ty: l.ty };
      }
      case 'concat': {
        const target = want ?? n.ty;
        return { t: ['prim', ['concat', tt.core(target.of)], [el(n.args[0], sc, target).t, el(n.args[1], sc, target).t]], ty: target };
      }
      case 'keys': case 'values': {
        const m = el(n.args[0], sc);
        if (m.ty.k !== 'map') throw new Refusal(`${op} of a value that is not a map`);
        return { t: ['prim', [op === 'keys' ? 'mapKeys' : 'mapValues', tt.core(m.ty.key), tt.core(m.ty.value)], [m.t]], ty: { k: 'list', of: op === 'keys' ? m.ty.key : m.ty.value } };
      }
      case 'get': {
        const c = el(n.args[0], sc);
        if (c.ty.k === 'list') return { t: ['prim', ['listGet', tt.core(c.ty.of)], [c.t, el(n.args[1], sc, NUMBER).t]], ty: { k: 'option', of: c.ty.of } };
        if (c.ty.k !== 'map') throw new Refusal('get of a value that is neither a list nor a map');
        return { t: ['prim', ['mapGet', tt.core(c.ty.key), tt.core(c.ty.value)], [c.t, el(n.args[1], sc, c.ty.key).t]], ty: { k: 'option', of: c.ty.value } };
      }
      case 'insert': case 'remove': {
        const target = want?.k === 'map' ? want : n.ty;
        if (target.k !== 'map') throw new Refusal(`${op} of a value that is not a map`);
        const KV = [tt.core(target.key), tt.core(target.value)];
        const m = el(n.args[0], sc, target).t, k = el(n.args[1], sc, target.key).t;
        if (op === 'remove') return { t: ['prim', ['mapRemove', ...KV], [m, k]], ty: target };
        return { t: ['prim', ['mapInsert', ...KV], [m, k, el(n.args[2], sc, target.value).t]], ty: target };
      }
      case 'format': {
        const text = /** @type {string} */ (/** @type {any} */ (n.args[0]).v);
        if (/\{:(?:\?|json)\}/.test(text)) throw new Refusal('format with {:?} or {:json} is outside the core (EX-48)');
        const pieces = text.split('{}');
        /** @type {Term[]} */
        const parts = [];
        pieces.forEach((p, i) => {
          if (p) parts.push(['str', p]);
          if (i + 1 < pieces.length) parts.push(shown(el(n.args[i + 1], sc)));
        });
        const t = parts.length ? parts.reduce((acc, p) => ['prim', ['strConcat'], [acc, p]]) : ['str', ''];
        return { t, ty: STRING };
      }
      case 'startsWith': case 'endsWith': return { t: ['prim', [op], [arg(0, STRING).t, arg(1, STRING).t]], ty: BOOL };
      case 'length': {
        const a = el(n.args[0], sc);
        if (a.ty.k === 'list') return { t: ['prim', ['listLen', tt.core(a.ty.of)], [a.t]], ty: U64 };
        return { t: ['prim', ['strLen'], [coerce(a, STRING)]], ty: U64 };
      }
      case 'trim': case 'snakeCase': return { t: ['prim', [op], [arg(0, STRING).t]], ty: STRING };
      case 'chars': return { t: ['prim', ['chars'], [arg(0, STRING).t]], ty: { k: 'list', of: STRING } };
      case 'isAsciiLowercase': case 'isAsciiUppercase': case 'isAsciiAlphabetic': case 'isAsciiDigit': case 'isAsciiAlphanumeric': {
        const cls = { isAsciiLowercase: 'lower', isAsciiUppercase: 'upper', isAsciiAlphabetic: 'alpha', isAsciiDigit: 'digit', isAsciiAlphanumeric: 'alnum' }[op];
        return { t: ['prim', ['asciiAll', cls], [arg(0, STRING).t]], ty: BOOL };
      }
      case 'fail': {
        if (!sig.errors) throw new Refusal('fail without errors');
        return { t: ['fail', el(n.args[0], sc, sig.errors).t], ty: NEVER };
      }
      case 'toJson': {
        const a = el(n.args[0], sc);
        return { t: ['prim', ['toJson', tt.core(a.ty)], [a.t]], ty: JSON_T };
      }
      case 'decode': {
        const t = /** @type {FnType} */ (n.res);
        return { t: ['prim', ['fromJson', tt.core(t)], [arg(0, JSON_T).t]], ty: { k: 'result', ok: t, err: STRING } };
      }
      case 'jsonGet': case 'jsonAt': {
        const at = op === 'jsonGet' ? 5 : 4;
        const v = arg(0, JSON_T);
        const alts = JSON_KINDS.map(([, kt], i) => {
          if (i !== at) return ['none'];
          const s2 = push(sc, '#', /** @type {FnType} */ (kt));
          return op === 'jsonGet' ? ['prim', ['mapGet', 'str', 'json'], [['var', 0], el(n.args[1], s2, STRING).t]] : ['prim', ['listGet', 'json'], [['var', 0], el(n.args[1], s2, NUMBER).t]];
        });
        return { t: ['case', ['prim', ['jsonView'], [v.t]], alts], ty: { k: 'option', of: JSON_T } };
      }
      case 'asString': case 'asNumber': case 'asBool': case 'asArray': case 'asObject': case 'isNull': {
        const kind = { asString: 'String', asNumber: 'Number', asBool: 'Bool', asArray: 'Array', asObject: 'Object', isNull: 'Null' }[op];
        const v = arg(0, JSON_T);
        const alts = JSON_KINDS.map(([k]) => (op === 'isNull' ? ['bool', k === kind] : k === kind ? ['some', ['var', 0]] : ['none']));
        return { t: ['case', ['prim', ['jsonView'], [v.t]], alts], ty: /** @type {FnType} */ (n.ty) };
      }
    }
    const I64_RANGE = INT_RANGES.i64;
    switch (op) {
      case 'toLowerAscii': case 'toUpperAscii': return { t: ['prim', [op === 'toLowerAscii' ? 'lower' : 'upper'], [arg(0, STRING).t]], ty: STRING };
      case 'split': return { t: ['prim', ['split'], [arg(0, STRING).t, arg(1, STRING).t]], ty: { k: 'list', of: STRING } };
      case 'join': return { t: ['prim', ['join'], [arg(0, { k: 'list', of: STRING }).t, arg(1, STRING).t]], ty: STRING };
      case 'slice': return { t: ['prim', ['slice'], [arg(0, STRING).t, arg(1, NUMBER).t, arg(2, NUMBER).t]], ty: STRING };
      case 'replace': return { t: ['prim', ['replace'], [arg(0, STRING).t, arg(1, STRING).t, arg(2, STRING).t]], ty: STRING };
      case 'parseInt': return { t: ['prim', ['parseInt', ...I64_RANGE], [arg(0, STRING).t]], ty: { k: 'result', ok: I64, err: STRING } };
      case 'parseNumber': return { t: ['prim', ['parseNum'], [arg(0, STRING).t]], ty: { k: 'result', ok: NUMBER, err: STRING } };
      case 'isInteger': return { t: ['prim', ['isInteger'], [arg(0, NUMBER).t]], ty: BOOL };
      case 'formatFixed': return { t: ['prim', ['formatFixed', /** @type {any} */ (n.args[1]).v], [arg(0, NUMBER).t]], ty: STRING };
      case 'matches': case 'regexFind': case 'captures': case 'replaceRegex': {
        const prim = { matches: 'reTest', regexFind: 'reFind', captures: 'reCaptures', replaceRegex: 'reReplace' }[op];
        const pat = /** @type {any} */ (n.args[1]).v;
        const args = op === 'replaceRegex' ? [arg(0, STRING).t, arg(2, STRING).t] : [arg(0, STRING).t];
        return { t: ['prim', [prim, pat], args], ty: /** @type {FnType} */ (n.ty) };
      }
      case 'parseDate': case 'parseOffset': return { t: ['prim', [op, ...I64_RANGE], [arg(0, STRING).t]], ty: /** @type {FnType} */ (n.ty) };
      case 'parseInstant': return { t: ['prim', ['parseInstant'], [arg(0, STRING).t]], ty: /** @type {FnType} */ (n.ty) };
      case 'formatDate': return { t: ['prim', ['formatDate', ...I64_RANGE], [arg(0, I64).t]], ty: STRING };
      case 'formatInstant': return { t: ['prim', ['formatInstant'], [arg(0, NUMBER).t]], ty: STRING };
      case 'year': case 'month': case 'dayOfMonth': case 'weekday':
        return { t: ['prim', ['datePart', ['year', 'month', 'dayOfMonth', 'weekday'].indexOf(op), ...I64_RANGE], [arg(0, I64).t]], ty: I64 };
      case 'dateOf': return { t: ['prim', ['dateOf', ...I64_RANGE], [arg(0, NUMBER).t, arg(1, I64).t]], ty: I64 };
      case 'startOfDate': return { t: ['prim', ['startOf', ...I64_RANGE], [arg(0, I64).t, arg(1, I64).t]], ty: TIMESTAMP };
      case 'addMonths': return { t: ['prim', ['addMonths', ...I64_RANGE], [arg(0, I64).t, arg(1, I64).t]], ty: I64 };
    }
    throw new Refusal(`${op} is outside the core (EX-48)`);
  };

  /** @type {Scope} */
  let sc = { names: [], tys: [], fnames: [], ftys: [], kind: {} };
  for (const p of [...sig.params].reverse()) sc = p.type.k === 'fn' ? fpush(sc, p.name, p.type) : push(sc, p.name, p.type);
  /** @type {[string, Term][]} */
  const lets = [];
  sig.lets.forEach((/** @type {FnAst} */ l, /** @type {number} */ i) => {
    const name = sig.fn.data.let[i].name;
    if (l.ty?.k === 'fn') {
      lets.push(['letFn', farg(l, sc)]);
      sc = fpush(sc, name, l.ty);
      return;
    }
    const r = el(l, sc);
    lets.push(['let', inferable(r)]);
    sc = push(sc, name, r.ty);
  });
  let body = el(sig.body, sc, sig.returns).t;
  for (let i = lets.length - 1; i >= 0; i--) body = [lets[i][0], lets[i][1], body];
  return body;
}

/**
 * Elaborate every usable function of a model into one core program, in an order where each calls only those
 * before it. Functions the surface checks refuse are left out; those outside the core are listed with the reason.
 * @param {Model} model
 * @returns {{program: {types: any[], fns: any[]}, index: Map<string, number>, refused: Map<string, string>, sigs: Map<string, any>, table: TypeTable}}
 */
export function elaborateProgram(model) {
  const { sigs } = analyzeFunctions(model);
  const tt = new TypeTable();
  /** @type {Map<string, number>} */
  const index = new Map();
  /** @type {Map<string, string>} */
  const refused = new Map();
  /** @type {any[]} */
  const fns = [];
  const usable = (/** @type {string} */ id) => {
    const s = sigs.get(id);
    return !!s?.ok && !!s.body && [...callees(sigs, id)].every((c) => sigs.get(c)?.ok);
  };
  /** @type {Set<string>} */
  const visiting = new Set();
  /** @param {string} id */
  const visit = (id) => {
    if (index.has(id) || refused.has(id) || visiting.has(id)) return;
    visiting.add(id);
    const s = /** @type {any} */ (sigs.get(id));
    for (const c of callees(sigs, id)) if (c !== id) visit(c);
    try {
      const body = elaborateBody(tt, s, sigs, index);
      const rec = selfRecursion(s);
      const data = s.params.filter((/** @type {any} */ p) => p.type.k !== 'fn');
      const fps = s.params.filter((/** @type {any} */ p) => p.type.k === 'fn');
      fns.push({
        params: data.map((/** @type {any} */ p) => tt.core(p.type)),
        ret: tt.core(s.returns),
        ...(s.errors ? { err: tt.core(s.errors) } : {}),
        ...(rec.position !== undefined ? { dec: data.indexOf(s.params[rec.position]) } : {}),
        ...(fps.length ? { fps: fps.map((/** @type {any} */ p) => coreFn(tt, p.type)) } : {}),
        body,
      });
      index.set(id, fns.length - 1);
    } catch (e) {
      if (!(e instanceof Refusal)) throw e;
      refused.set(id, e.message);
    }
    visiting.delete(id);
  };
  for (const id of sigs.keys()) if (usable(id)) visit(id);
  return { program: { types: tt.types, fns }, index, refused, sigs, table: tt };
}

/**
 * A value of the JavaScript evaluator as a core value (JSON), the format fn.run reads.
 * @param {TypeTable} tt @param {FnType} t @param {any} v @returns {any}
 */
export function toCore(tt, t, v) {
  switch (t.k) {
    case 'prim': case 'alias': {
      const c = tt.core(t);
      if (c === 'unit') return null;
      if (c === 'num') return ratText(v);
      if (c === 'json') return jsonToCore(v);
      return v;
    }
    case 'enum': return [t.values.indexOf(v), []];
    case 'struct': return t.fields.map((f) => toCore(tt, fieldType(f), v[f.name] ?? null));
    case 'union': {
      const i = t.variants.findIndex((x) => x.name === v.variant);
      return [i, t.variants[i].fields.map((f) => toCore(tt, fieldType(f), v.fields[f.name] ?? null))];
    }
    case 'list': return v.map((/** @type {any} */ x) => toCore(tt, t.of, x));
    case 'option': return v === null ? null : [toCore(tt, t.of, v)];
    case 'map': return [...v.entries()].map(([k, x]) => [toCore(tt, t.key, k), toCore(tt, t.value, x)]);
    case 'result': return v.variant === 'Ok' ? { ok: toCore(tt, t.ok, v.fields.value) } : { err: toCore(tt, t.err, v.fields.error) };
    default: throw new Refusal(`a value of ${typeText(t)}`);
  }
}

/**
 * A core value (JSON) as a value of the JavaScript evaluator; a rational number becomes the nearest double.
 * @param {FnType} t @param {any} j @returns {any}
 */
export function fromCore(t, j) {
  switch (t.k) {
    case 'prim': case 'alias': {
      if (primName(t) === 'unit') return UNIT;
      if (primName(t) === 'json') return jsonFromCore(j);
      if (typeof j === 'string' && isNumberType(t)) {
        const [n, d = '1'] = j.split('/');
        return Number(n) / Number(d);
      }
      return j;
    }
    case 'enum': return t.values[j[0]];
    case 'struct': return Object.freeze(Object.fromEntries(t.fields.map((f, i) => [f.name, fromCore(fieldType(f), j[i])])));
    case 'union': {
      const v = t.variants[j[0]];
      return new UnionValue(t.id, v.name, Object.fromEntries(v.fields.map((f, i) => [f.name, fromCore(fieldType(f), j[1][i])])));
    }
    case 'list': return Object.freeze(j.map((/** @type {any} */ x) => fromCore(t.of, x)));
    case 'option': return j === null ? null : fromCore(t.of, j[0]);
    case 'map': return new Map(j.map((/** @type {any} */ [k, x]) => [fromCore(t.key, k), fromCore(t.value, x)]));
    case 'result': return 'ok' in j ? ok(fromCore(t.ok, j.ok)) : errOf(fromCore(t.err, j.err));
    default: return j;
  }
}

/** A JSON value as the core's json value: [kind, payload], an object's members in key order. @param {any} v @returns {any} */
export function jsonToCore(v) {
  if (v === null) return [0, null];
  if (typeof v === 'boolean') return [1, v];
  if (typeof v === 'number') return [2, ratText(v)];
  if (typeof v === 'string') return [3, v];
  if (Array.isArray(v)) return [4, v.map(jsonToCore)];
  const m = v instanceof Map ? v : new Map(Object.entries(v));
  return [5, [...m.keys()].sort(cmpScalar).map((k) => [k, jsonToCore(m.get(k))])];
}

/** Strings by Unicode scalar values. @param {string} a @param {string} b */
function cmpScalar(a, b) {
  const x = [...a], y = [...b];
  for (let i = 0; i < Math.min(x.length, y.length); i++) {
    const d = /** @type {number} */ (x[i].codePointAt(0)) - /** @type {number} */ (y[i].codePointAt(0));
    if (d) return d;
  }
  return x.length - y.length;
}

/** A core json value as a JSON value. @param {any} j @returns {any} */
export function jsonFromCore(j) {
  const [k, x] = j;
  if (k === 0) return null;
  if (k === 2) { const [n, d = '1'] = String(x).split('/'); return Number(n) / Number(d); }
  if (k === 4) return x.map(jsonFromCore);
  if (k === 5) return Object.fromEntries(x.map((/** @type {any} */ [key, y]) => [key, jsonFromCore(y)]));
  return x;
}

/** The kind of an evaluation error of the JavaScript evaluator. @param {string} message */
export function jsFaultKind(message) {
  if (/^Integer overflow/.test(message)) return 'overflow';
  if (/^Division by zero/.test(message)) return 'divZero';
  return `other: ${message}`;
}

/** Whether a fault of the Lean core is the kind of a JavaScript one: the core tells an operand or a conversion out of range from an overflow. @param {string} js @param {string} lean */
export const sameFault = (js, lean) => js === lean || (js === 'overflow' && ['operand', 'outOfRange'].includes(lean));

/**
 * Run function `id` of an elaborated program on the Lean core.
 * @param {ReturnType<typeof elaborateProgram>} p @param {string} id @param {any[]} args JavaScript values
 * @returns {{value: any} | {error: any} | {fault: string}} the value, the declared error (JavaScript values) or the fault kind
 */
export function runOnLean(p, id, args) {
  initLean();
  const s = p.sigs.get(id);
  const core = s.params.map((/** @type {any} */ q, /** @type {number} */ i) => toCore(p.table, q.type, args[i]));
  const r = leanCall('fn.run', { program: p.program, fn: p.index.get(id), args: core });
  if (!r.ok) throw new Error(`fn.run refused function "${id}": ${r.error}`);
  if ('error' in r.value) return { fault: r.value.error };
  const v = r.value.value;
  if (!s.errors) return { value: fromCore(s.returns, v) };
  return 'ok' in v ? { value: fromCore(s.returns, v.ok) } : { error: fromCore(s.errors, v.err) };
}

/**
 * Run function `id` on the JavaScript evaluator.
 * @param {ReturnType<typeof elaborateProgram>} p @param {Model} model @param {string} id @param {any[]} args
 * @returns {{value: any} | {error: any} | {fault: string}}
 */
export function runOnJs(p, model, id, args) {
  try {
    return runFunction(model, p.sigs.get(id), p.sigs, args);
  } catch (e) {
    if (e instanceof FnEvalError) return { fault: jsFaultKind(e.message) };
    throw e;
  }
}

/**
 * An outcome as JSON in the examples' form, with maps in key order, for comparison and reports.
 * @param {any} s the signature @param {{value: any} | {error: any} | {fault: string}} o
 */
export function outcomeJson(s, o) {
  if ('fault' in o) return { fault: o.fault };
  if ('error' in o) return { error: canonical(encodeTyped(s.errors, o.error)) };
  return { result: canonical(encodeTyped(s.returns, o.value)) };
}

/** JSON with object keys sorted, so two outcomes compare by value. @param {any} j @returns {any} */
function canonical(j) {
  if (Array.isArray(j)) return j.map(canonical);
  if (j && typeof j === 'object') return Object.fromEntries(Object.keys(j).sort().map((k) => [k, canonical(j[k])]));
  return j;
}

/** Whether two outcomes agree: equal values or declared errors, or faults of the same kind. @param {any} a JavaScript @param {any} b Lean */
export function agree(a, b) {
  if ('fault' in a || 'fault' in b) return 'fault' in a && 'fault' in b && sameFault(a.fault, b.fault);
  return JSON.stringify(a) === JSON.stringify(b);
}

/**
 * Run every example of every function of a model through both evaluators.
 * @param {Model} model
 * @returns {{compared: {fn: string, example: number, js: any, lean: any, agree: boolean}[], refused: {fn: string, reason: string, examples: number}[]}}
 */
export function compareExamples(model) {
  const p = elaborateProgram(model);
  /** @type {{fn: string, example: number, js: any, lean: any, agree: boolean}[]} */
  const compared = [];
  for (const [id, i] of p.index) {
    void i;
    const s = p.sigs.get(id);
    (s.fn.data.examples ?? []).forEach((/** @type {any} */ ex, /** @type {number} */ k) => {
      let args;
      try {
        const r = resolvedExample(model, s, ex);
        args = s.params.map((/** @type {any} */ q, /** @type {number} */ j) => decodeValue(q.type, r.args[j], `args.${q.name}`));
      } catch {
        return;
      }
      const js = outcomeJson(s, runOnJs(p, model, id, args));
      const lean = outcomeJson(s, runOnLean(p, id, args));
      compared.push({ fn: id, example: k + 1, js, lean, agree: agree(js, lean) });
    });
  }
  const refused = [...p.refused].map(([fn, reason]) => ({ fn, reason, examples: (p.sigs.get(fn).fn.data.examples ?? []).length }));
  return { compared, refused };
}

/** The id of the function of surface case i of the case table. @param {any} c @param {number} i */
export const caseFunctionId = (c, i) => c.id ?? `fc-case-${i + 1}`;

/**
 * The specification of the case table (tests/fixtures/fn-cases.json): its types, its shared functions and one
 * function per surface case.
 * @param {any} table @returns {string}
 */
export function caseTableSpec(table) {
  return JSON.stringify({
    exegra: '0.1',
    system: { id: 'fn-cases', name: 'Business-language cases' },
    types: table.types,
    functions: [
      ...table.functions,
      ...table.cases.map((/** @type {any} */ c, /** @type {number} */ i) => ({ id: caseFunctionId(c, i), description: c.name, ...c.function })),
    ],
  });
}

/**
 * Run surface case i on both evaluators.
 * @param {ReturnType<typeof elaborateProgram>} p @param {Model} model @param {any} c @param {number} i
 * @returns {{js: any, lean: any}}
 */
export function runSurfaceCase(p, model, c, i) {
  const id = caseFunctionId(c, i);
  const s = p.sigs.get(id);
  if (!s?.ok) throw new Error(`case "${c.name}" does not type: ${p.refused.get(id) ?? 'see validate'}`);
  if (!p.index.has(id)) throw new Error(`case "${c.name}" is refused: ${p.refused.get(id)}`);
  const args = s.params.map((/** @type {any} */ q) => decodeValue(q.type, c.args[q.name] ?? null, `args.${q.name}`));
  return { js: outcomeJson(s, runOnJs(p, model, id, args)), lean: outcomeJson(s, runOnLean(p, id, args)) };
}

/** Run a core case on the Lean core: its reply, or {refused} with the checker's reason. @param {any} c */
export function runCoreCase(c) {
  initLean();
  const r = leanCall('fn.run', { program: c.program, fn: c.fn, args: c.args });
  return r.ok ? r.value : { refused: r.error };
}

export { RESULT_TYPE };
