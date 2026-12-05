import { isExpr, isSort, isVarExpr, sort } from "./build.js";
import type { ConstSym, FnSym, PredSym, Sort, VarExpr } from "./build.js";
import { freshName } from "./names.js";
import { freeVarTerms, freeVars } from "./ops.js";
import type { Formula, Term } from "./types.js";

// ── Model Options & Domain Representation ───────────────────────────────────

export interface ModelOptions {
  /**
   * When `true` (default), an uninterpreted constant `c` whose `c.name` is present in
   * `domain(c.sort)` (by `Object.is`, e.g. string domains) evaluates to `c.name`.
   */
  readonly herbrandConsts?: boolean;
  /**
   * When `true`, uninterpreted predicates evaluate to `false` instead of throwing. Default: `false`.
   */
  readonly closedWorld?: boolean;
}

interface DomainEntry {
  readonly elements: readonly unknown[];
  readonly set: ReadonlySet<unknown>;
  readonly hasPositiveZero: boolean;
  readonly hasNegativeZero: boolean;
}

interface ConstEntry {
  readonly sortName: string;
  readonly value: unknown;
}

interface FnEntry {
  readonly argSorts: readonly string[];
  readonly retSort: string;
  readonly impl: (...args: unknown[]) => unknown;
}

interface PredEntry {
  readonly argSorts: readonly string[];
  readonly impl: (...args: unknown[]) => boolean;
}

function buildDomainEntry(sortName: string, rawElements: readonly unknown[]): DomainEntry {
  if (!Array.isArray(rawElements) || rawElements.length === 0) {
    throw new Error(`Domain for sort "${sortName}" must be a non-empty array`);
  }
  const elements: unknown[] = [];
  const set = new Set<unknown>();
  let hasPositiveZero = false;
  let hasNegativeZero = false;

  for (const item of rawElements) {
    if (item === 0) {
      if (Object.is(item, -0)) {
        if (!hasNegativeZero) {
          hasNegativeZero = true;
          elements.push(item);
        }
      } else if (!hasPositiveZero) {
        hasPositiveZero = true;
        elements.push(item);
      }
    } else if (!set.has(item)) {
      set.add(item);
      elements.push(item);
    }
  }

  return { elements: Object.freeze(elements), set, hasPositiveZero, hasNegativeZero };
}

function domainContains(dom: DomainEntry, value: unknown): boolean {
  if (value === 0) {
    return Object.is(value, -0) ? dom.hasNegativeZero : dom.hasPositiveZero;
  }
  return dom.set.has(value);
}

// ── Strongly Typed Multi-Sorted FiniteModel ─────────────────────────────────

/**
 * Immutable, strongly typed many-sorted Tarski structure (finite model).
 * Construct with `defineModel()` and populate fluently via `.domain()`, `.const()`, `.fn()`, and `.pred()`.
 */
export class FiniteModel {
  readonly #domains: ReadonlyMap<string, DomainEntry>;
  readonly #consts: ReadonlyMap<string, ConstEntry>;
  readonly #fns: ReadonlyMap<string, FnEntry>;
  readonly #preds: ReadonlyMap<string, PredEntry>;
  readonly #herbrandConsts: boolean;
  readonly #closedWorld: boolean;

  constructor(
    options: ModelOptions = {},
    state?: {
      readonly domains: ReadonlyMap<string, DomainEntry>;
      readonly consts: ReadonlyMap<string, ConstEntry>;
      readonly fns: ReadonlyMap<string, FnEntry>;
      readonly preds: ReadonlyMap<string, PredEntry>;
    },
  ) {
    this.#herbrandConsts = options.herbrandConsts ?? true;
    this.#closedWorld = options.closedWorld ?? false;
    this.#domains = state?.domains ?? new Map();
    this.#consts = state?.consts ?? new Map();
    this.#fns = state?.fns ?? new Map();
    this.#preds = state?.preds ?? new Map();
  }

  /** Register a non-empty finite domain of values for sort `s`. */
  domain<T>(s: Sort<T>, elements: readonly T[]): FiniteModel {
    if (!isSort(s)) throw new TypeError("domain() expects a Sort handle as its first argument");
    const entry = buildDomainEntry(s.name, elements);
    for (const [constName, cEntry] of this.#consts) {
      if (cEntry.sortName === s.name && !domainContains(entry, cEntry.value)) {
        throw new Error(
          `Constant "${constName}" value is outside domain for sort "${s.name}"`,
        );
      }
    }
    const domains = new Map(this.#domains);
    domains.set(s.name, entry);
    return this.#clone({ domains });
  }

  /** Interpret a 0-ary constant `sym` as `value` (validated against `domain(sym.sort)` via `Object.is`). */
  const<T>(sym: ConstSym<T>, value: NoInfer<T>): FiniteModel {
    if (!isExpr(sym) || sym.term.kind !== "fn" || sym.term.args.length !== 0) {
      throw new TypeError("const() expects a ConstSym handle created by constant()");
    }
    const dom = this.#domains.get(sym.sort.name);
    if (!dom) {
      throw new Error(
        `Domain for sort "${sym.sort.name}" must be declared before .const("${sym.name}", ...)`,
      );
    }
    if (!domainContains(dom, value)) {
      throw new Error(
        `Constant "${sym.name}" value is outside domain of sort "${sym.sort.name}"`,
      );
    }
    const consts = new Map(this.#consts);
    consts.set(sym.name, { sortName: sym.sort.name, value });
    return this.#clone({ consts });
  }

  /** Interpret an `n`-ary function symbol `sym` (`n >= 1`). Return values are checked against `domain(sym.retSort)`. */
  fn<Args extends readonly unknown[], Ret>(sym: FnSym<Args, Ret>, impl: (...args: Args) => Ret): FiniteModel {
    if (typeof sym !== "function" || (sym as { kind?: unknown }).kind !== "fn-sym") {
      throw new TypeError("fn() expects a FnSym handle created by fn()");
    }
    if (typeof impl !== "function") {
      throw new TypeError(`Interpretation for function "${sym.name}" must be a function`);
    }
    const fns = new Map(this.#fns);
    fns.set(sym.name, {
      argSorts: sym.argSorts.map((s) => s.name),
      retSort: sym.retSort.name,
      impl: impl as unknown as (...args: unknown[]) => unknown,
    });
    return this.#clone({ fns });
  }

  /** Interpret an `n`-ary predicate symbol `sym` (`n >= 0`). */
  pred<Args extends readonly unknown[]>(sym: PredSym<Args>, impl: (...args: Args) => boolean): FiniteModel {
    if (typeof sym !== "function" || (sym as { kind?: unknown }).kind !== "pred-sym") {
      throw new TypeError("pred() expects a PredSym handle created by predicate()");
    }
    if (typeof impl !== "function") {
      throw new TypeError(`Interpretation for predicate "${sym.name}" must be a function`);
    }
    const preds = new Map(this.#preds);
    preds.set(sym.name, {
      argSorts: sym.argSorts.map((s) => s.name),
      impl: impl as unknown as (...args: unknown[]) => boolean,
    });
    return this.#clone({ preds });
  }

  /** True when a domain has been registered for `s`. */
  hasSort(s: Sort<any>): boolean {
    return this.#domains.has(s.name);
  }

  /** Return the registered finite domain elements for `s`. */
  getDomain<T>(s: Sort<T>): readonly T[] {
    return this.#requireDomain(s.name).elements as readonly T[];
  }

  #clone(patch: {
    readonly domains?: ReadonlyMap<string, DomainEntry>;
    readonly consts?: ReadonlyMap<string, ConstEntry>;
    readonly fns?: ReadonlyMap<string, FnEntry>;
    readonly preds?: ReadonlyMap<string, PredEntry>;
  }): FiniteModel {
    return new FiniteModel(
      { herbrandConsts: this.#herbrandConsts, closedWorld: this.#closedWorld },
      {
        domains: patch.domains ?? this.#domains,
        consts: patch.consts ?? this.#consts,
        fns: patch.fns ?? this.#fns,
        preds: patch.preds ?? this.#preds,
      },
    );
  }

  #requireDomain(sortName: string): DomainEntry {
    const dom = this.#domains.get(sortName);
    if (!dom) {
      throw new Error(`Sort "${sortName}" has no registered domain in FiniteModel`);
    }
    return dom;
  }

  /** @package */
  _domainForSort(sortName: string): DomainEntry {
    return this.#requireDomain(sortName);
  }

  /** @package */
  _evalTerm(term: Term, env: ReadonlyMap<string, unknown>): unknown {
    if (term.kind === "var") {
      if (!env.has(term.name)) {
        throw new Error(`Unbound free variable "${term.label ?? term.name}"`);
      }
      return env.get(term.name);
    }

    if (term.args.length === 0) {
      const explicit = this.#consts.get(term.name);
      if (explicit !== undefined) {
        if (term.sort !== undefined && explicit.sortName !== term.sort) {
          throw new Error(
            `Constant "${term.name}" was interpreted in sort "${explicit.sortName}", expected "${term.sort}"`,
          );
        }
        const dom = this.#requireDomain(explicit.sortName);
        if (!domainContains(dom, explicit.value)) {
          throw new Error(`Constant "${term.name}" value is outside domain of sort "${explicit.sortName}"`);
        }
        return explicit.value;
      }

      if (this.#herbrandConsts) {
        if (term.sort !== undefined) {
          const dom = this.#requireDomain(term.sort);
          if (domainContains(dom, term.name)) return term.name;
        } else if (this.#domains.size === 1) {
          const [onlyDom] = this.#domains.values();
          if (onlyDom && domainContains(onlyDom, term.name)) return term.name;
        }
      }

      throw new Error(`Uninterpreted constant "${term.name}"`);
    }

    const fnEntry = this.#fns.get(term.name);
    if (!fnEntry) throw new Error(`Uninterpreted function "${term.name}"`);
    if (term.args.length !== fnEntry.argSorts.length) {
      throw new Error(
        `Function "${term.name}" expects ${fnEntry.argSorts.length} argument${fnEntry.argSorts.length === 1 ? "" : "s"}, got ${term.args.length}`,
      );
    }
    const argValues = term.args.map((arg, idx) => {
      const val = this._evalTerm(arg, env);
      const expectedDom = this.#requireDomain(fnEntry.argSorts[idx]!);
      if (!domainContains(expectedDom, val)) {
        throw new Error(
          `Argument ${idx + 1} of function "${term.name}" evaluated outside domain of sort "${fnEntry.argSorts[idx]}"`,
        );
      }
      return val;
    });
    const result = fnEntry.impl(...argValues);
    const retDom = this.#requireDomain(fnEntry.retSort);
    if (!domainContains(retDom, result)) {
      throw new Error(
        `Function "${term.name}" returned ${String(result)}, which is outside domain of sort "${fnEntry.retSort}"`,
      );
    }
    return result;
  }

  /** @package */
  _evalFormula(formula: Formula, env: Map<string, unknown>): boolean {
    switch (formula.kind) {
      case "true":
        return true;
      case "false":
        return false;
      case "eq":
        return Object.is(this._evalTerm(formula.left, env), this._evalTerm(formula.right, env));
      case "pred": {
        const predEntry = this.#preds.get(formula.name);
        if (!predEntry) {
          if (this.#closedWorld) return false;
          throw new Error(`Uninterpreted predicate "${formula.name}"`);
        }
        if (formula.args.length !== predEntry.argSorts.length) {
          throw new Error(
            `Predicate "${formula.name}" expects ${predEntry.argSorts.length} argument${predEntry.argSorts.length === 1 ? "" : "s"}, got ${formula.args.length}`,
          );
        }
        const argValues = formula.args.map((arg, idx) => {
          const val = this._evalTerm(arg, env);
          const expectedDom = this.#requireDomain(predEntry.argSorts[idx]!);
          if (!domainContains(expectedDom, val)) {
            throw new Error(
              `Argument ${idx + 1} of predicate "${formula.name}" evaluated outside domain of sort "${predEntry.argSorts[idx]}"`,
            );
          }
          return val;
        });
        return Boolean(predEntry.impl(...argValues));
      }
      case "not":
        return !this._evalFormula(formula.arg, env);
      case "and":
        return this._evalFormula(formula.left, env) && this._evalFormula(formula.right, env);
      case "or":
        return this._evalFormula(formula.left, env) || this._evalFormula(formula.right, env);
      case "implies":
        return !this._evalFormula(formula.left, env) || this._evalFormula(formula.right, env);
      case "iff":
        return this._evalFormula(formula.left, env) === this._evalFormula(formula.right, env);
      case "forall": {
        const dom = this.#requireDomain(formula.sort);
        const previous = env.get(formula.var);
        const had = env.has(formula.var);
        try {
          for (const element of dom.elements) {
            env.set(formula.var, element);
            if (!this._evalFormula(formula.body, env)) return false;
          }
          return true;
        } finally {
          if (had) env.set(formula.var, previous);
          else env.delete(formula.var);
        }
      }
      case "exists": {
        const dom = this.#requireDomain(formula.sort);
        const previous = env.get(formula.var);
        const had = env.has(formula.var);
        try {
          for (const element of dom.elements) {
            env.set(formula.var, element);
            if (this._evalFormula(formula.body, env)) return true;
          }
          return false;
        } finally {
          if (had) env.set(formula.var, previous);
          else env.delete(formula.var);
        }
      }
    }
  }
}

/** Create a fluent, strongly typed `FiniteModel` builder. */
export function defineModel(options?: ModelOptions): FiniteModel {
  return new FiniteModel(options);
}

// ── Variable Assignments & Evaluation ───────────────────────────────────────

/** A sort-checked binding of a free variable `variable` to a domain value `value`. */
export interface VarBinding<out T = unknown> {
  readonly variable: VarExpr<T>;
  readonly value: T;
}

/** Bind a typed logic variable `variable` to a concrete value of its sort for `evaluate()`. */
export function assign<T>(variable: VarExpr<T>, value: NoInfer<T>): VarBinding<T> {
  if (!isVarExpr(variable)) {
    throw new TypeError("assign expects a VarExpr as its first argument");
  }
  return { variable, value };
}

/** Evaluate a `Formula` in `model` under optional sort-checked free-variable `bindings`. */
export function evaluate(formula: Formula, model: FiniteModel, bindings: readonly VarBinding[] = []): boolean {
  const env = new Map<string, unknown>();
  for (const b of bindings) {
    if (!isVarExpr(b.variable)) {
      throw new TypeError("Invalid variable binding passed to evaluate()");
    }
    const dom = model._domainForSort(b.variable.sort.name);
    if (!domainContains(dom, b.value)) {
      throw new Error(
        `Assigned value for variable "${b.variable.label}" is outside domain of sort "${b.variable.sort.name}"`,
      );
    }
    env.set(b.variable.id, b.value);
  }
  return model._evalFormula(formula, env);
}

// ── Typed Relational Queries ────────────────────────────────────────────────

/** Maps a tuple of `VarExpr` handles to the corresponding tuple of TypeScript domain value types. */
export type VarsTuple<Vars extends readonly VarExpr<any>[]> = {
  -readonly [I in keyof Vars]: Vars[I] extends VarExpr<infer T> ? T : never;
};

export interface QueryAssignmentsOptions {
  /** Maximum satisfying rows returned. Default: 100. */
  readonly limit?: number;
}

export interface QueryAssignmentsResult<Row extends readonly unknown[] = readonly unknown[]> {
  readonly rows: Row[];
  readonly total: number;
  readonly truncated: boolean;
}

function flattenConjuncts(formula: Formula): Formula[] {
  if (formula.kind !== "and") return [formula];
  return [...flattenConjuncts(formula.left), ...flattenConjuncts(formula.right)];
}

/**
 * Enumerates typed tuples over each variable's declared sort domain that satisfy `formula`.
 * Top-level conjuncts are evaluated as soon as all their free variables are bound, pruning dead branches early.
 */
export function queryAssignments<const Vars extends readonly VarExpr<any>[]>(
  vars: Vars,
  formula: Formula,
  model: FiniteModel,
  options: QueryAssignmentsOptions = {},
): QueryAssignmentsResult<VarsTuple<Vars>> {
  const limit = options.limit ?? 100;
  for (const v of vars) {
    if (!isVarExpr(v)) throw new TypeError("queryAssignments expects an array of VarExpr handles");
    model._domainForSort(v.sort.name);
  }

  const varIds = new Set(vars.map((v) => v.id));
  for (const fv of freeVarTerms(formula)) {
    if (!varIds.has(fv.name)) {
      throw new Error(`Free variable "${fv.label ?? fv.name}" in formula is missing from query variables`);
    }
  }

  const uniqueVars: VarExpr<any>[] = [];
  const seenVarIds = new Set<string>();
  for (const v of vars) {
    if (!seenVarIds.has(v.id)) {
      seenVarIds.add(v.id);
      uniqueVars.push(v);
    }
  }

  const conjuncts = flattenConjuncts(formula).map((sub) => ({
    formula: sub,
    free: freeVars(sub),
  }));

  const unaryScore = (id: string): number =>
    conjuncts.filter((c) => c.free.size === 1 && c.free.has(id)).length;
  const searchVars = [...uniqueVars].sort((a, b) => unaryScore(b.id) - unaryScore(a.id));

  const boundAtStep: Formula[][] = searchVars.map((_, idx) => {
    const bound = new Set(searchVars.slice(0, idx + 1).map((v) => v.id));
    const prev = new Set(searchVars.slice(0, idx).map((v) => v.id));
    return conjuncts
      .filter((c) => [...c.free].every((id) => bound.has(id)) && ![...c.free].every((id) => prev.has(id)))
      .map((c) => c.formula);
  });
  const zeroVarChecks = conjuncts.filter((c) => c.free.size === 0).map((c) => c.formula);

  const env = new Map<string, unknown>();
  for (const checkFormula of zeroVarChecks) {
    if (!model._evalFormula(checkFormula, env)) {
      return { rows: [], total: 0, truncated: false };
    }
  }

  const rows: VarsTuple<Vars>[] = [];
  let total = 0;

  const search = (depth: number): void => {
    if (depth === searchVars.length) {
      total++;
      if (rows.length < limit) {
        const tuple = vars.map((v) => env.get(v.id)) as VarsTuple<Vars>;
        rows.push(tuple);
      }
      return;
    }
    const targetVar = searchVars[depth]!;
    const dom = model._domainForSort(targetVar.sort.name);
    const checks = boundAtStep[depth]!;
    for (const element of dom.elements) {
      env.set(targetVar.id, element);
      let ok = true;
      for (const checkFormula of checks) {
        if (!model._evalFormula(checkFormula, env)) {
          ok = false;
          break;
        }
      }
      if (ok) search(depth + 1);
    }
    env.delete(targetVar.id);
  };

  search(0);
  return { rows, total, truncated: total > limit };
}

// ── Counterexample Extraction ───────────────────────────────────────────────

export interface CounterexampleOptions {
  /** Maximum falsifying bindings returned. Default: 25. */
  readonly limit?: number;
}

export interface CounterexampleResult {
  readonly holds: boolean;
  /** Number of candidate premise/domain tuples tested. */
  readonly checked: number;
  /** Falsifying witness bindings keyed by disambiguated quantifier variable display labels. */
  readonly violations: Record<string, unknown>[];
  /** Falsifying witness tuples in outermost-to-innermost universal quantifier order. */
  readonly tuples: unknown[][];
  readonly truncated: boolean;
}

interface BinderInfo {
  readonly id: string;
  readonly sortName: string;
  readonly displayLabel: string;
  readonly varExpr: VarExpr<unknown>;
}

function makeSyntheticVarExpr(id: string, sortName: string, displayLabel: string): VarExpr<unknown> {
  const s = sort(sortName);
  return {
    kind: "expr",
    id,
    label: displayLabel,
    sort: s,
    term: { kind: "var", name: id, sort: sortName, label: displayLabel },
  };
}

/**
 * Checks a closed sentence (with fast premise pruning for `∀x₁…xₖ. Premise -> Conclusion`)
 * and returns concrete falsifying witness bindings over each quantifier's declared sort domain.
 */
export function counterexamples(
  sentence: Formula,
  model: FiniteModel,
  options: CounterexampleOptions = {},
): CounterexampleResult {
  const limit = options.limit ?? 25;
  if (freeVars(sentence).size > 0) {
    throw new Error("counterexamples expects a closed sentence; use queryAssignments for open formulas");
  }

  const binders: BinderInfo[] = [];
  const seenIds = new Set<string>();
  const usedLabels = new Set<string>();
  let body: Formula = sentence;

  while (body.kind === "forall" && !seenIds.has(body.var)) {
    seenIds.add(body.var);
    const base = body.label ?? body.var;
    const displayLabel = !usedLabels.has(base) ? base : freshName(base, usedLabels);
    usedLabels.add(displayLabel);
    model._domainForSort(body.sort);
    binders.push({
      id: body.var,
      sortName: body.sort,
      displayLabel,
      varExpr: makeSyntheticVarExpr(body.var, body.sort, displayLabel),
    });
    body = body.body;
  }

  if (binders.length === 0) {
    const holds = model._evalFormula(sentence, new Map());
    return {
      holds,
      checked: 1,
      violations: holds ? [] : [{}],
      tuples: holds ? [] : [[]],
      truncated: false,
    };
  }

  if (body.kind === "implies") {
    const leftFree = freeVars(body.left);
    const premiseBinders = binders.filter((b) => leftFree.has(b.id));
    const unusedBinders = binders.filter((b) => !leftFree.has(b.id));

    const candidates = queryAssignments(
      premiseBinders.map((b) => b.varExpr),
      body.left,
      model,
      { limit: Number.MAX_SAFE_INTEGER },
    );

    const violations: Record<string, unknown>[] = [];
    const tuples: unknown[][] = [];
    let totalViolations = 0;
    let checked = 0;
    const env = new Map<string, unknown>();

    const checkUnused = (idx: number): void => {
      if (idx === unusedBinders.length) {
        checked++;
        if (!model._evalFormula(body.right, env)) {
          totalViolations++;
          if (violations.length < limit) {
            const record: Record<string, unknown> = {};
            const tuple: unknown[] = [];
            for (const b of binders) {
              const val = env.get(b.id);
              record[b.displayLabel] = val;
              tuple.push(val);
            }
            violations.push(record);
            tuples.push(tuple);
          }
        }
        return;
      }
      const u = unusedBinders[idx]!;
      const dom = model._domainForSort(u.sortName);
      for (const element of dom.elements) {
        env.set(u.id, element);
        checkUnused(idx + 1);
      }
      env.delete(u.id);
    };

    for (const candidateTuple of candidates.rows) {
      env.clear();
      for (let i = 0; i < premiseBinders.length; i++) {
        env.set(premiseBinders[i]!.id, candidateTuple[i]);
      }
      checkUnused(0);
    }

    return {
      holds: totalViolations === 0,
      checked,
      violations,
      tuples,
      truncated: totalViolations > limit,
    };
  }

  const totalDomainTuples = binders.reduce(
    (acc, b) => acc * model._domainForSort(b.sortName).elements.length,
    1,
  );
  const negated: Formula = { kind: "not", arg: body };
  const found = queryAssignments(
    binders.map((b) => b.varExpr),
    negated,
    model,
    { limit },
  );

  const tuples: unknown[][] = found.rows.map((row) => [...row]);
  const violations: Record<string, unknown>[] = found.rows.map((row) => {
    const record: Record<string, unknown> = {};
    for (let i = 0; i < binders.length; i++) {
      record[binders[i]!.displayLabel] = row[i];
    }
    return record;
  });

  return {
    holds: found.total === 0,
    checked: totalDomainTuples,
    violations,
    tuples,
    truncated: found.truncated,
  };
}
