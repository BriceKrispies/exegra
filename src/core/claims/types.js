// The types of claim evaluation and the ids of its evaluators (src/core/claims.js is the entry point).

/** @typedef {import('../types.js').Model} Model */
/** @typedef {import('../types.js').Entity} Entity */

/**
 * @typedef {{ summary: string, entities: string[], path?: string[], scenario?: string, stepIndex?: number,
 *   reason?: string, trace?: import('../refinement.js').RefinementStep[], run?: string[] }} Counterexample
 *   reason and trace: a refines claim's failing check and the steps of the implementation behavior up to it
 *   run: an explored counterexample's steps, as exegra prove lists them
 * @typedef {{ id: string, kind: string, ref: string, supports: boolean, recorded: 'pass'|'fail'|'none', detail?: string,
 *   title?: string, proofs?: string[], derived?: boolean, revision?: 'matches'|'unknown', stale?: boolean, freshness?: 'fresh'|'unverifiable' }} EvidenceItem
 *   derived: a Concordance result applied from the project's results file (src/core/concordance.js), not a spec entity;
 *   revision: for a derived item, whether its results file named this text's specSha256 ("unknown" when its results file names none);
 *   stale: its recorded result was recorded on another tree (its stamp differs from the current one): a stale pass is
 *   read as no result (`recorded` is "none"), a stale fail still contradicts; freshness: of a result read as it is
 *   (unverifiable: no current stamp to compare with)
 * @typedef {{ code: string, severity: 'warning'|'info', message: string, entityId: string }} ClaimDiagnostic
 *   claim.not-expressible: a claim stated at a cut names an element hidden inside a block of that cut, or selects part of a block;
 *   claim.stale-evidence, claim.stale-theorem: a recorded fact was recorded for other files than the current ones;
 *   claim.fact-refused: a fact did not meet the Lean fact schema and was left out;
 *   claim.freshness-unverifiable: recorded facts were read with no current stamp to compare (the browser bundle)
 * @typedef {{
 *   claimId: string, kind: string, method: string|null,
 *   status: 'proved'|'verified'|'supported'|'model-holds'|'weak'|'asserted'|'violated'|'inconclusive'|'not-evaluated',
 *   evaluator: string, semanticHash: string, scope: string, explanation: string,
 *   assumptions: string[], involved: string[], counterexample?: Counterexample,
 *   evidence: EvidenceItem[], negatives?: NegativeRun[], qualifiers?: import('./qualify.js').Qualifiers, modelledBy?: {claimId: string, status: string}[],
 *   freshness?: 'fresh'|'stale'|'unverifiable', diagnostics?: ClaimDiagnostic[], stage?: string,
 *   notModelled?: {index: number, kind: string, why: string}[],
 *   dataCases?: ReturnType<typeof import('../data-cases.js').evaluateDataCases>['dataCases'],
 *   fidelity?: any,
 *   verdict?: import('../verdict.js').Status & {established: boolean}
 *   mutation?: {mutants: number, killed: number, reason: string, survivors?: string[]},
 *   footprint?: import('../footprints.js').Footprint, level?: {hierarchy: string, cut: string}, basis?: {counts: Record<string, number>, basis: string, text: string}
 * }} ClaimResult
 *   status: the word the Lean verdict is shown with (Exegra.Verdict.label); verdict: the status tuple Lean decided
 *   (formal/Exegra/Verdict.lean), and whether it is shown established (proved, fresh, no open assumption);
 *   modelledBy: on a requirement, the claims whose `models` property names it, with their statuses (declaration order);
 *   freshness: present when the status rests on recorded facts (evidence results, a Lean theorem check, an external
 *   tool's outcome): fresh when each was recorded on the current stamps, stale when one was not (the status is then
 *   never positive: not-evaluated, or violated by a contradicting fact), unverifiable when no current stamp was given
 * @typedef {{ scenario: string, faults: string[], violated: boolean, outcome: string, stepIndex?: number, explanation: string,
 *   kind?: 'environmental'|'defect'|'sole-writer-defect' }} NegativeRun
 *   one declared negative of a trace claim: its scenario run with the scenario's faults plus `faults`; kind: what its
 *   faults are (an environmental fault, a defect transition, or one that is the only way to violate the claim)
 * @typedef {Object} Recorded
 * @property {Record<string, { outcome: 'pass'|'fail'|'not-run', detail?: string, ranAt?: string, stamp?: string, observed?: unknown }>} [results]
 *   outcomes of executing evidence entities, keyed by evidence id (written by `exegra verify`);
 *   not-run counts as no result; stamp: the records stamp of the tree it was recorded on (tools/tree-stamp.js)
 * @property {Record<string, { outcome: 'pass'|'fail', status?: string, detail?: string, proofs?: string[], stamp?: string }>} [claims]
 *   outcomes an external verification tool established per claim, keyed by claim id
 * @property {string} [tool]  the tool that wrote `claims`
 * @property {{id: string, claim: string, title: string, ref: string, outcome: 'pass'|'fail', revision?: 'matches'|'unknown', detail?: string, proofs?: string[]}[]} [derived]
 *   Concordance results for claims, applied by src/core/concordance.js; never recorded back to results.json
 * @property {Record<string, {outcome: 'pass'|'fail'|'not-run', stamp?: string, kind?: import('../verdict.js').FactKind, detail?: string}>} [assumptions]
 *   facts about assumptions (an import scan), keyed by assumption id, with the records stamp they were recorded on
 * @property {Record<string, import('../metric-claims.js').MeasurementFile>} [measurements]
 *   the measurement files metric claims' calibrations name, as the shell read them now (never written to results.json)
 * @property {{version?: number, semanticHash?: string, operators?: string[], scope?: string[]|null,
 *   perClaim?: Record<string, {mutants: number, killed: number, refused?: number, kills?: Record<string, string>, survivors?: string[]}>}} [mutation]
 *   the recorded model-mutation result (specs/<project>/mutation/results.json, exegra mutate --record), read with
 *   the results and never written back to results.json; a claim reads weak when its current record has mutants and
 *   none was killed (src/core/claims/mutation.js)
 * @property {Record<string, TheoremCheck>} [theorems]
 *   what Lean reported about theorems named by lean-theorem claims, keyed by theorem name, or by
 *   "<package>:<theorem name>" for a theorem of a Lean package the project declares (theoremKey)
 *   (tools/lean-theorems.js, recorded by `exegra verify`)
 * @typedef {{found: boolean, kind?: string, kernel?: string, axioms?: string[],
 *   about?: Record<string, {kind: string, inStatement: boolean, implementedBy?: string|null, extern?: boolean, partial?: boolean}>,
 *   lean?: string, checkedAt?: string, statementHash?: string, formalHash?: string, stamp?: string, package?: string}} TheoremCheck
 *   formalHash: the hash of the formal/ sources the check ran on (tools/tree-stamp.js formalSourcesHash), or of
 *   the sources of the Lean package `package` (leanPackageHash);
 *   statementHash: sha256 of the theorem's type as Lean printed it; stamp: the records stamp of the tree
 * @typedef {{tree: string|null, formal: string|null, lean?: Record<string, string|null>}} Stamps
 *   the current stamps a read compares recorded facts with (tools/tree-stamp.js currentStamps); lean holds the
 *   source hash of each Lean package the project declares; null where none can be computed (the browser bundle),
 *   which makes the freshness of every recorded fact unverifiable
 */

/**
 * @typedef {{recorded?: Recorded|null, stamps?: Stamps|null, assumptionFacts?: AssumptionFact[], atCut?: string|{hierarchy: string, blocks: string[]}|null,
 *   explorations?: import('./qualify.js').ExplorationInput|null}} EvalOptions
 *   atCut: evaluate every claim stated at a cut at this cut instead (a declared cut id, or a hierarchy and the blocks of an
 *   interactive cut): what a view shows for a level-bound claim at the cut it draws (WG-5695). Other claims are unaffected.
 *   explorations: the explorer's results for trace claims whose scenarios have other runs than the scripted one
 *   (cli/explorations.js); a claim with no result for such a scenario is not verified (EX-22)
 * @typedef {{assumption: string, outcome: 'pass'|'fail'|'not-run', kind?: import('../verdict.js').FactKind,
 *   stamp?: string|null, detail?: string}} AssumptionFact
 *   a fact about an assumption: the assumption holds (pass) or is refuted (fail), with the stamp it was recorded on
 * @typedef {{role: 'check'|'evidence'|'pending'|'derived'|'external'|'theorem'|'assumption'|'metric', id: string}} FactRole
 *   which source a fact sent to Lean came from (evidence id, assumption id, or the claim id)
 * @typedef {{
 *   entity: Entity, method: string|null, ev: any, family: 'none'|'model'|'metric'|'evidence'|'lean'|'fidelity',
 *   r: any, evidence: (EvidenceItem & {raw?: string, stamp?: string|null})[], claim: import('../verdict.js').VerdictClaim,
 *   facts: import('../verdict.js').Fact[], roles: FactRole[], outside?: any, theorem?: string, about?: string[],
 *   assumptionFacts: AssumptionFact[], metricParts?: {id: string, role: string, index: number}[]
 * }} Prepared
 */

/**
 * @typedef {{model: Model, hash: string, recorded: Recorded|undefined, stamps: Stamps|null, assumptionFacts: AssumptionFact[], atCut?: EvalOptions['atCut'], explorations?: EvalOptions['explorations'],
 *   evaluateClaim: (model: Model, claimId: string) => ClaimResult}} Ctx
 *   evaluateClaim: evaluates another claim (a transfers claim reads its source's status); passed in to keep the modules acyclic
 */

/** @typedef {{ outcome: string, scope: string, explanation: string, selected: string[], counterexample?: Counterexample, negatives?: NegativeRun[], vacuous?: boolean, weak?: NegativeRun[] }} Outcome */

/**
 * @typedef {Outcome & {outcome: 'pass'|'fail'|'undecided', evaluator: string, vacuous: boolean, weak: NegativeRun[]} & Record<string, any>} ModelResult
 *   the result of a model evaluator: vacuous when the check held only because it exercised nothing; weak the negatives
 *   that did not break it. Neither changes the outcome or the text yet.
 */

export const STRUCTURAL = 'exegra.structural/0.1';
export const TRACE = 'exegra.trace/0.1';
export const EVIDENCE = 'exegra.evidence/0.1';
export const METRIC = 'exegra.metric/0.1';
export const REFINEMENT = 'exegra.refinement/0.1';
export const COMPOSITION = 'exegra.composition/0.1';
export const LEAN = 'lean.kernel';
export const JOURNEY = 'exegra.journey/0.1';
export const REPLAY = 'exegra.replay/0.1';
