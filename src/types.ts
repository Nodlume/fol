/**
 * Data types for many-sorted first-order logic: terms, formulas, signatures,
 * substitutions, and validation diagnostics. Every node is a plain readonly
 * object discriminated by its `kind` field.
 */

// ── Terms ───────────────────────────────────────────────────────────────────

/**
 * A sorted logic variable.
 *
 * `name` is a unique variable identifier (such as `"v1"`) for capture-free identity,
 * `sort` is the declared sort name, and `label` is the human-readable display name (such as `"x"`).
 */
export interface Var {
  readonly kind: "var";
  readonly name: string;
  readonly sort: string;
  readonly label?: string;
}

/** A function application. A constant is a function symbol with `args: []`. */
export interface Fn {
  readonly kind: "fn";
  readonly name: string;
  readonly args: readonly Term[];
  readonly sort?: string;
}

/** Any term, discriminated by `kind` (`"var"` or `"fn"`). */
export type Term = Var | Fn;

// ── Formulas ────────────────────────────────────────────────────────────────

/** The constant formulas: `kind` alone distinguishes truth (`"true"`) from falsity (`"false"`). */
export interface Truth {
  readonly kind: "true" | "false";
}

/** A predicate applied to terms. A propositional atom is a predicate with `args: []`. */
export interface Pred {
  readonly kind: "pred";
  readonly name: string;
  readonly args: readonly Term[];
}

/** Same-sort equality between two terms. `a != b` is represented as `not(eq(a, b))`. */
export interface Eq {
  readonly kind: "eq";
  readonly left: Term;
  readonly right: Term;
}

/** Negation of a formula; also how disequality is expressed (see `Eq`). */
export interface Not {
  readonly kind: "not";
  readonly arg: Formula;
}

/** The binary connectives, used directly as the `kind` of a `Binary` node. */
export type Connective = "and" | "or" | "implies" | "iff";

/** A binary connective applied to two subformulas; one node shape serves every `Connective`. */
export interface Binary {
  readonly kind: Connective;
  readonly left: Formula;
  readonly right: Formula;
}

/** The quantifier kinds, used directly as the `kind` of a `Quantified` node. */
export type Quantifier = "forall" | "exists";

/** A quantifier binding a single sorted variable (`var` matches `Var.name` in `body`). */
export interface Quantified {
  readonly kind: Quantifier;
  readonly var: string;
  readonly sort: string;
  readonly label?: string;
  readonly body: Formula;
}

/** An atomic formula: a predicate application or an equality. */
export type Atom = Pred | Eq;

/**
 * Any formula, discriminated by `kind`. `Binary` and `Quantified` take their
 * `kind` values from `Connective` and `Quantifier`, so a switch on `kind` covers
 * those strings rather than `"binary"` or `"quantified"`.
 */
export type Formula = Truth | Atom | Not | Binary | Quantified;

// ── Signatures ──────────────────────────────────────────────────────────────

/** Sort declaration of a function or constant symbol (`args: []` for constants). */
export interface FnDecl {
  readonly args: readonly string[];
  readonly ret: string;
}

/** Alias for `FnDecl`. */
export type FnSignature = FnDecl;

/** Many-sorted signature declaring sorts, constants/functions, and predicates. */
export interface Signature {
  /** Declared sort names. */
  readonly sorts: ReadonlySet<string>;
  /** Function and constant symbols mapped to argument sorts and return sort. Constants have `args: []`. */
  readonly fns: ReadonlyMap<string, FnDecl>;
  /** Predicate symbols mapped to argument sorts. Propositional atoms have `[]`. */
  readonly preds: ReadonlyMap<string, readonly string[]>;
}

// ── Substitutions and diagnostics ───────────────────────────────────────────

/** Maps variable IDs (`Var.name`) to replacement terms. */
export type Substitution = ReadonlyMap<string, Term>;

/** Machine-readable category of a `Diagnostic`, for matching without parsing `message`. */
export type DiagnosticCode =
  | "unknown-symbol"
  | "unknown-sort"
  | "wrong-kind"
  | "arity-mismatch"
  | "sort-mismatch"
  | "invalid-name"
  /** Input to `decodeFormula()` is not a well-formed AST (missing or mistyped field, unknown kind, too deep). */
  | "malformed"
  /** A free variable where `decodeFormula()` was asked for a closed sentence. */
  | "free-variable";

/** Location of a value inside an AST: the property names and array indexes leading to it from the root. */
export type DiagnosticPath = readonly (string | number)[];

/** A static validation problem reported by `check()` or `decodeFormula()`. */
export interface Diagnostic {
  readonly code: DiagnosticCode;
  /** The symbol, sort, or variable identifier the diagnostic refers to. */
  readonly symbol: string;
  readonly message: string;
  /** Where the problem is, when known. Set by `decodeFormula()` for `malformed` diagnostics. */
  readonly path?: DiagnosticPath;
}
