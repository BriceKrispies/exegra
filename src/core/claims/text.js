// Wording helpers shared by the claim evaluators.

/** @param {string[]} xs */
export function unique(xs) {
  return [...new Set(xs)];
}

/** "a", "a and b", "a, b and c". @param {string[]} xs */
export function list(xs) {
  if (xs.length <= 1) return xs.join('');
  return `${xs.slice(0, -1).join(', ')} and ${xs[xs.length - 1]}`;
}

/** @param {string} s */
export function capitalise(s) {
  return s ? s[0].toUpperCase() + s.slice(1) : s;
}

/** @param {number} n @param {string} one @param {string} many */
export const plural = (n, one, many) => `${n} ${n === 1 ? one : many}`;
