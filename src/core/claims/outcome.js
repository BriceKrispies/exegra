// The undecided outcome every evaluator falls back to.

/** @typedef {import('./types.js').Outcome} Outcome */

/**
 * @param {string} scope @param {string} explanation @param {string[]} [selected]
 * @param {boolean} [vacuous] the check would hold only because it has nothing to look at
 * @returns {Outcome}
 */
export function inconclusive(scope, explanation, selected = [], vacuous = false) {
  return { outcome: 'undecided', scope, explanation, selected, ...(vacuous ? { vacuous: true } : {}) };
}

/**
 * A model evaluator's result typed: vacuous and weak always present, nothing else changed.
 * @param {any} r @returns {import('./types.js').ModelResult}
 */
export function typed(r) {
  return { ...r, vacuous: r.vacuous === true, weak: Array.isArray(r.weak) ? r.weak : [] };
}
