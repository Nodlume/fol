/** Reserved logical keywords; they cannot name a sort, variable, constant, function, or predicate. */
export const RESERVED_WORDS: ReadonlySet<string> = new Set([
  "forall",
  "exists",
  "not",
  "and",
  "or",
  "implies",
  "iff",
  "true",
  "false",
]);

/** Source of the identifier pattern for sorts, variables, functions, and predicates. */
export const IDENTIFIER_SOURCE = "[\\p{L}_][\\p{L}\\p{N}_']*";

const IDENTIFIER = new RegExp(`^${IDENTIFIER_SOURCE}$`, "u");
const NUMERAL = /^[0-9]+$/;

/** True for a name usable as a sort, variable, function, or predicate: a letter or `_`, then letters, digits, `_`, or `'`. */
export function isIdentifier(name: string): boolean {
  return IDENTIFIER.test(name) && !RESERVED_WORDS.has(name);
}

/** True for a string of decimal digits. Numerals are valid constant names only. */
export function isNumeral(name: string): boolean {
  return NUMERAL.test(name);
}

/**
 * True for any non-empty, non-reserved, control-free constant symbol.
 * Constants outside `isIdentifier` / `isNumeral` (such as URL paths `/tools/foo`)
 * are rendered as quoted literals by printers.
 */
export function isConstantName(name: string): boolean {
  return name.length > 0 && !RESERVED_WORDS.has(name) && !/[\u0000-\u001f\u007f]/.test(name);
}

/** True when a constant must be double-quoted in ASCII/Unicode output. */
export function needsConstantQuotes(name: string): boolean {
  return !isIdentifier(name) && !isNumeral(name);
}

/** Returns a variable name based on `base` that is not in `avoid`, e.g. `x` -> `x1`, `x1` -> `x2`. */
export function freshName(base: string, avoid: ReadonlySet<string>): string {
  const root = base.replace(/[0-9]+$/, "") || base;
  for (let i = 1; ; i++) {
    const candidate = `${root}${i}`;
    if (!avoid.has(candidate)) return candidate;
  }
}
