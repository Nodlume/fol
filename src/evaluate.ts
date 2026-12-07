/**
 * Finite-model semantics for many-sorted first-order formulas: an immutable
 * `FiniteModel` builder, Tarski-style truth evaluation under variable bindings,
 * enumeration of satisfying assignments for open formulas, and extraction of
 * falsifying witnesses for universally quantified sentences. Predicates can be
 * given as callbacks or as indexed tuple relations, and every entry point
 * accepts a step and time budget.
 */
import { isExpr, isSort, isVarExpr, sort } from "./build.js";
import type { ConstSym, FnSym, PredSym, Sort, VarExpr } from "./build.js";
import { nextFreshName } from "./names.js";
import { freeVarTerms, freeVars } from "./ops.js";
import type { Formula, Term } from "./types.js";

// ── Model Options & Domain Representation ───────────────────────────────────

/**
 * Interpretation defaults for a `FiniteModel`. They are fixed when the model is
 * created and carried unchanged into every model derived from it via the builder methods.
 */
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
  /** Present when the predicate was given as a tuple relation via `FiniteModel.relation()`. */
  readonly relation?: RelationIndex;
}

/**
 * Stored tuples of a relation, deduplicated, with an index per argument
 * position from value to the tuples holding that value there.
 */
interface RelationIndex {
  readonly rows: readonly (readonly unknown[])[];
  readonly byPosition: readonly ReadonlyMap<unknown, readonly (readonly unknown[])[]>[];
  readonly has: (args: readonly unknown[]) => boolean;
}

/**
 * Builds a `RelationIndex`. Values are interned to small integers so tuple
 * membership is one string-keyed lookup; `-0` gets its own id because `Map`
 * would otherwise merge it with `+0`, unlike the `Object.is` equality used
 * everywhere else.
 */
function buildRelationIndex(arity: number, tuples: Iterable<readonly unknown[]>): RelationIndex {
  const ids = new Map<unknown, number>();
  const NEG_ZERO_ID = -1;
  const idOf = (value: unknown, create: boolean): number | undefined => {
    if (Object.is(value, -0)) return NEG_ZERO_ID;
    let id = ids.get(value);
    if (id === undefined && create) {
      id = ids.size;
      ids.set(value, id);
    }
    return id;
  };
  const keyOf = (tuple: readonly unknown[], create: boolean): string | undefined => {
    let key = "";
    for (const value of tuple) {
      const id = idOf(value, create);
      if (id === undefined) return undefined;
      key += `${id},`;
    }
    return key;
  };

  const keys = new Set<string>();
  const rows: (readonly unknown[])[] = [];
  const byPosition: Map<unknown, (readonly unknown[])[]>[] = Array.from({ length: arity }, () => new Map());
  for (const tuple of tuples) {
    const row = Object.freeze([...tuple]);
    const key = keyOf(row, true)!;
    if (keys.has(key)) continue;
    keys.add(key);
    rows.push(row);
    for (let i = 0; i < arity; i++) {
      let bucket = byPosition[i]!.get(row[i]);
      if (!bucket) {
        bucket = [];
        byPosition[i]!.set(row[i], bucket);
      }
      bucket.push(row);
    }
  }
  for (const posMap of byPosition) {
    for (const bucket of posMap.values()) Object.freeze(bucket);
  }
  return Object.freeze({
    rows: Object.freeze(rows),
    byPosition: Object.freeze(byPosition),
    has: (args: readonly unknown[]) => {
      const key = keyOf(args, false);
      return key !== undefined && keys.has(key);
    },
  });
}

// ── Budgets ─────────────────────────────────────────────────────────────────

/**
 * Limits on how much work an evaluation may do. A step is one formula node
 * evaluated or one candidate value tried for a variable, so `maxSteps` bounds
 * the work regardless of how expensive the formula is.
 */
export interface BudgetOptions {
  /** Maximum number of steps. Default: unlimited. */
  readonly maxSteps?: number;
  /** Wall-clock limit in milliseconds, measured from the start of the call. Default: unlimited. */
  readonly timeoutMs?: number;
}

/**
 * Thrown by `evaluate()` when its budget runs out. `queryAssignments()` and
 * `counterexamples()` do not throw it: they return partial results with
 * `exhausted: true` instead.
 */
export class BudgetExceededError extends Error {
  /** Steps performed before the budget ran out. */
  readonly steps: number;
  /** Which limit was reached. */
  readonly reason: "steps" | "time";

  constructor(steps: number, reason: "steps" | "time") {
    super(
      reason === "steps"
        ? `Evaluation budget of ${steps} steps exhausted`
        : `Evaluation time limit reached after ${steps} steps`,
    );
    this.name = "BudgetExceededError";
    this.steps = steps;
    this.reason = reason;
  }
}

/** How many steps pass between clock reads when a time limit is set. */
const CLOCK_CHECK_INTERVAL = 256;

/** Step counter shared by one top-level call. */
class Budget {
  steps = 0;
  readonly #maxSteps: number;
  readonly #deadline: number;

  constructor(options: BudgetOptions = {}) {
    const { maxSteps, timeoutMs } = options;
    if (maxSteps !== undefined && !(typeof maxSteps === "number" && Number.isSafeInteger(maxSteps) && maxSteps >= 0)) {
      throw new RangeError("maxSteps must be a non-negative integer");
    }
    if (timeoutMs !== undefined && !(typeof timeoutMs === "number" && Number.isFinite(timeoutMs) && timeoutMs >= 0)) {
      throw new RangeError("timeoutMs must be a finite non-negative number");
    }
    this.#maxSteps = maxSteps ?? Infinity;
    this.#deadline = timeoutMs === undefined ? Infinity : Date.now() + timeoutMs;
  }

  tick(): void {
    if (this.steps >= this.#maxSteps) throw new BudgetExceededError(this.steps, "steps");
    this.steps++;
    if (
      this.#deadline !== Infinity &&
      this.steps % CLOCK_CHECK_INTERVAL === 0 &&
      Date.now() > this.#deadline
    ) {
      throw new BudgetExceededError(this.steps, "time");
    }
  }
}

/**
 * Deduplicates a domain while preserving first-seen order. `Set` treats `+0` and `-0`
 * as equal, so zeros are tracked by separate flags to keep membership consistent with
 * the `Object.is` comparison used for equality atoms. Throws on an empty or non-array input.
 */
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

interface ModelAccess {
  readonly domainForSort: (sortName: string) => DomainEntry;
  readonly relationFor: (
    predName: string,
    arity: number,
  ) => { readonly relation: RelationIndex; readonly argSorts: readonly string[] } | undefined;
  readonly evalTerm: (term: Term, env: ReadonlyMap<string, unknown>, budget?: Budget, expectedSort?: string) => unknown;
  readonly evalFormula: (formula: Formula, env: Map<string, unknown>, budget?: Budget) => boolean;
}

const modelAccessMap = new WeakMap<FiniteModel, ModelAccess>();

function getModelAccess(model: FiniteModel): ModelAccess {
  const access = modelAccessMap.get(model);
  if (!access) throw new TypeError("Expected a FiniteModel instance");
  return access;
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
    modelAccessMap.set(this, {
      domainForSort: (sortName) => this.#requireDomain(sortName),
      relationFor: (predName, arity) => this.#relationFor(predName, arity),
      evalTerm: (term, env, budget, expectedSort) => this.#evalTerm(term, env, budget, expectedSort),
      evalFormula: (formula, env, budget) => this.#evalFormula(formula, env, budget),
    });
  }

  /** Register a non-empty finite domain of values for sort `s`. */
  domain<T>(s: Sort<T>, elements: readonly NoInfer<T>[]): FiniteModel {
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
  fn<Args extends readonly unknown[], Ret>(sym: FnSym<Args, Ret>, impl: (...args: NoInfer<Args>) => NoInfer<Ret>): FiniteModel {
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
  pred<Args extends readonly unknown[]>(sym: PredSym<Args>, impl: (...args: NoInfer<Args>) => boolean): FiniteModel {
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

  /**
   * Interpret an `n`-ary predicate symbol `sym` as a finite relation: `sym(a₁…aₙ)`
   * holds exactly when `[a₁…aₙ]` is one of `tuples`. Every value must already be
   * in the domain of its argument's sort. Duplicate tuples are ignored.
   *
   * Unlike a `pred()` callback, a relation is indexed, so `queryAssignments()`
   * and `counterexamples()` can enumerate the stored tuples to find candidate
   * values instead of trying every domain element.
   */
  relation<Args extends readonly unknown[]>(
    sym: PredSym<Args>,
    tuples: Iterable<Readonly<NoInfer<Args>>>,
  ): FiniteModel {
    if (typeof sym !== "function" || (sym as { kind?: unknown }).kind !== "pred-sym") {
      throw new TypeError("relation() expects a PredSym handle created by predicate()");
    }
    const argSorts = sym.argSorts.map((s) => s.name);
    const doms = argSorts.map((name) => {
      const dom = this.#domains.get(name);
      if (!dom) {
        throw new Error(`Domain for sort "${name}" must be declared before .relation("${sym.name}", ...)`);
      }
      return dom;
    });
    const checked: (readonly unknown[])[] = [];
    let index = 0;
    for (const tuple of tuples) {
      if (!Array.isArray(tuple) || tuple.length !== argSorts.length) {
        throw new Error(
          `Tuple ${index + 1} of relation "${sym.name}" must be an array of ${argSorts.length} value${argSorts.length === 1 ? "" : "s"}`,
        );
      }
      const snapshot: unknown[] = new Array(argSorts.length);
      for (let i = 0; i < argSorts.length; i++) {
        if (!Object.hasOwn(tuple, i)) {
          throw new Error(`Tuple ${index + 1} of relation "${sym.name}" contains a sparse array hole at position ${i + 1}`);
        }
        const cell = tuple[i];
        if (!domainContains(doms[i]!, cell)) {
          throw new Error(
            `Value ${String(cell)} at position ${i + 1} of tuple ${index + 1} of relation "${sym.name}" is outside domain of sort "${argSorts[i]}"`,
          );
        }
        snapshot[i] = cell;
      }
      checked.push(Object.freeze(snapshot));
      index++;
    }
    const relation = buildRelationIndex(argSorts.length, checked);
    const preds = new Map(this.#preds);
    preds.set(sym.name, { argSorts, impl: (...args) => relation.has(args), relation });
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

  #relationFor(
    predName: string,
    arity: number,
  ): { readonly relation: RelationIndex; readonly argSorts: readonly string[] } | undefined {
    const entry = this.#preds.get(predName);
    return entry?.relation && entry.argSorts.length === arity
      ? { relation: entry.relation, argSorts: entry.argSorts }
      : undefined;
  }

  #inferTermSort(term: Term): string | undefined {
    if (!term || typeof term !== "object") return undefined;
    if (term.kind === "var") return term.sort;
    if (term.kind === "fn") {
      if (term.sort !== undefined) return term.sort;
      if (term.args.length === 0) return this.#consts.get(term.name)?.sortName;
      return this.#fns.get(term.name)?.retSort;
    }
    return undefined;
  }

  #evalTerm(term: Term, env: ReadonlyMap<string, unknown>, budget?: Budget, expectedSort?: string): unknown {
    if (!term || typeof term !== "object") {
      throw new TypeError("Expected a term object");
    }
    if (term.kind === "var") {
      if (expectedSort !== undefined && term.sort !== expectedSort) {
        throw new TypeError(
          `Variable "${term.label ?? term.name}" has sort "${term.sort}", expected "${expectedSort}"`,
        );
      }
      if (!env.has(term.name)) {
        throw new Error(`Unbound free variable "${term.label ?? term.name}"`);
      }
      const val = env.get(term.name);
      const varDom = this.#requireDomain(term.sort);
      if (!domainContains(varDom, val)) {
        throw new TypeError(
          `Variable "${term.label ?? term.name}" value is outside domain of sort "${term.sort}"`,
        );
      }
      return val;
    }
    if (term.kind !== "fn") {
      throw new TypeError(`Unknown term kind ${JSON.stringify((term as { kind?: unknown }).kind)}`);
    }
    if (term.sort !== undefined && expectedSort !== undefined && term.sort !== expectedSort) {
      throw new TypeError(`Term "${term.name}" has sort "${term.sort}", expected "${expectedSort}"`);
    }

    if (term.args.length === 0) {
      const explicit = this.#consts.get(term.name);
      if (explicit !== undefined) {
        if (term.sort !== undefined && explicit.sortName !== term.sort) {
          throw new Error(
            `Constant "${term.name}" was interpreted in sort "${explicit.sortName}", expected "${term.sort}"`,
          );
        }
        if (expectedSort !== undefined && explicit.sortName !== expectedSort) {
          throw new TypeError(
            `Constant "${term.name}" was interpreted in sort "${explicit.sortName}", expected "${expectedSort}"`,
          );
        }
        const dom = this.#requireDomain(explicit.sortName);
        if (!domainContains(dom, explicit.value)) {
          throw new Error(`Constant "${term.name}" value is outside domain of sort "${explicit.sortName}"`);
        }
        return explicit.value;
      }

      if (this.#herbrandConsts) {
        const resolvedSort = term.sort ?? expectedSort;
        if (resolvedSort !== undefined) {
          const dom = this.#requireDomain(resolvedSort);
          if (domainContains(dom, term.name)) return term.name;
        } else if (this.#domains.size === 1) {
          const [onlyDom] = this.#domains.values();
          if (onlyDom && domainContains(onlyDom, term.name)) return term.name;
        }
      }

      throw new Error(`Uninterpreted constant "${term.name}"`);
    }

    budget?.tick();
    const fnEntry = this.#fns.get(term.name);
    if (!fnEntry) throw new Error(`Uninterpreted function "${term.name}"`);
    if (term.args.length !== fnEntry.argSorts.length) {
      throw new Error(
        `Function "${term.name}" expects ${fnEntry.argSorts.length} argument${fnEntry.argSorts.length === 1 ? "" : "s"}, got ${term.args.length}`,
      );
    }
    if (term.sort !== undefined && term.sort !== fnEntry.retSort) {
      throw new TypeError(
        `Function "${term.name}" has return sort "${fnEntry.retSort}", expected "${term.sort}"`,
      );
    }
    if (expectedSort !== undefined && fnEntry.retSort !== expectedSort) {
      throw new TypeError(
        `Function "${term.name}" has return sort "${fnEntry.retSort}", expected "${expectedSort}"`,
      );
    }
    const argValues = term.args.map((arg, idx) => {
      const val = this.#evalTerm(arg, env, budget, fnEntry.argSorts[idx]);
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

  #evalFormula(formula: Formula, env: Map<string, unknown>, budget?: Budget): boolean {
    if (!formula || typeof formula !== "object") {
      throw new TypeError("Expected a formula object");
    }
    budget?.tick();
    switch (formula.kind) {
      case "true":
        return true;
      case "false":
        return false;
      case "eq": {
        const expectedSort = this.#inferTermSort(formula.left) ?? this.#inferTermSort(formula.right);
        return Object.is(
          this.#evalTerm(formula.left, env, budget, expectedSort),
          this.#evalTerm(formula.right, env, budget, expectedSort),
        );
      }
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
          if (idx > 0 && idx % 64 === 0) budget?.tick();
          const val = this.#evalTerm(arg, env, budget, predEntry.argSorts[idx]);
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
      case "not": {
        let parity = true;
        let cur: Formula = formula.arg;
        while (cur && typeof cur === "object" && cur.kind === "not") {
          budget?.tick();
          parity = !parity;
          cur = cur.arg;
        }
        const inner = this.#evalFormula(cur, env, budget);
        return parity ? !inner : inner;
      }
      case "and": {
        const rights: Formula[] = [formula.right];
        let leftmost: Formula = formula.left;
        while (leftmost && typeof leftmost === "object" && leftmost.kind === "and") {
          budget?.tick();
          rights.push(leftmost.right);
          leftmost = leftmost.left;
        }
        if (!this.#evalFormula(leftmost, env, budget)) return false;
        for (let i = rights.length - 1; i >= 0; i--) {
          if (!this.#evalFormula(rights[i]!, env, budget)) return false;
        }
        return true;
      }
      case "or": {
        const rights: Formula[] = [formula.right];
        let leftmost: Formula = formula.left;
        while (leftmost && typeof leftmost === "object" && leftmost.kind === "or") {
          budget?.tick();
          rights.push(leftmost.right);
          leftmost = leftmost.left;
        }
        if (this.#evalFormula(leftmost, env, budget)) return true;
        for (let i = rights.length - 1; i >= 0; i--) {
          if (this.#evalFormula(rights[i]!, env, budget)) return true;
        }
        return false;
      }
      case "implies":
        return !this.#evalFormula(formula.left, env, budget) || this.#evalFormula(formula.right, env, budget);
      case "iff":
        return this.#evalFormula(formula.left, env, budget) === this.#evalFormula(formula.right, env, budget);
      case "forall": {
        const dom = this.#requireDomain(formula.sort);
        const previous = env.get(formula.var);
        const had = env.has(formula.var);
        try {
          for (const element of dom.elements) {
            env.set(formula.var, element);
            if (!this.#evalFormula(formula.body, env, budget)) return false;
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
            if (this.#evalFormula(formula.body, env, budget)) return true;
          }
          return false;
        } finally {
          if (had) env.set(formula.var, previous);
          else env.delete(formula.var);
        }
      }
      default:
        throw new TypeError(`Unknown formula kind ${JSON.stringify((formula as { kind?: unknown }).kind)}`);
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

function assertVariableSorts(formula: Formula, envSorts?: ReadonlyMap<string, string>): void {
  const boundSorts: Array<{ readonly id: string; readonly sort: string }> = [];
  const freeSorts = new Map<string, string>();

  const findBound = (id: string): string | undefined => {
    for (let i = boundSorts.length - 1; i >= 0; i--) {
      if (boundSorts[i]!.id === id) return boundSorts[i]!.sort;
    }
    return undefined;
  };

  const checkTerm = (t: Term): void => {
    if (!t || typeof t !== "object") throw new TypeError("Expected a term object");
    if (t.kind === "var") {
      const bound = findBound(t.name);
      if (bound !== undefined) {
        if (t.sort !== bound) {
          throw new TypeError(
            `Variable "${t.label ?? t.name}" has sort "${t.sort}" at use site, but its binder declared sort "${bound}"`,
          );
        }
        return;
      }
      const prevFree = freeSorts.get(t.name);
      if (prevFree !== undefined && prevFree !== t.sort) {
        throw new TypeError(
          `Free variable "${t.label ?? t.name}" appears with conflicting sorts "${prevFree}" and "${t.sort}"`,
        );
      }
      freeSorts.set(t.name, t.sort);
      if (envSorts) {
        const envSort = envSorts.get(t.name);
        if (envSort !== undefined && envSort !== t.sort) {
          throw new TypeError(
            `Sort mismatch for free variable "${t.label ?? t.name}": formula expects "${t.sort}", got "${envSort}"`,
          );
        }
      }
      return;
    }
    if (t.kind !== "fn") throw new TypeError(`Unknown term kind ${JSON.stringify((t as { kind?: unknown }).kind)}`);
    for (const arg of t.args) checkTerm(arg);
  };

  const checkFormula = (rootFormula: Formula): void => {
    type Task = { readonly kind: "f"; readonly f: Formula } | { readonly kind: "pop" };
    const stack: Task[] = [{ kind: "f", f: rootFormula }];
    while (stack.length > 0) {
      const task = stack.pop()!;
      if (task.kind === "pop") {
        boundSorts.pop();
        continue;
      }
      const f = task.f;
      if (!f || typeof f !== "object") throw new TypeError("Expected a formula object");
      switch (f.kind) {
        case "true":
        case "false":
          break;
        case "pred":
          for (const arg of f.args) checkTerm(arg);
          break;
        case "eq":
          checkTerm(f.left);
          checkTerm(f.right);
          break;
        case "not":
          stack.push({ kind: "f", f: f.arg });
          break;
        case "and":
        case "or":
        case "implies":
        case "iff":
          stack.push({ kind: "f", f: f.right }, { kind: "f", f: f.left });
          break;
        case "forall":
        case "exists":
          boundSorts.push({ id: f.var, sort: f.sort });
          stack.push({ kind: "pop" }, { kind: "f", f: f.body });
          break;
        default:
          throw new TypeError(`Unknown formula kind ${JSON.stringify((f as { kind?: unknown }).kind)}`);
      }
    }
  };

  checkFormula(formula);
}

/**
 * Evaluate a `Formula` in `model` under optional sort-checked free-variable `bindings`.
 * Throws `BudgetExceededError` if `options.maxSteps` or `options.timeoutMs` runs out.
 */
export function evaluate(
  formula: Formula,
  model: FiniteModel,
  bindings: readonly VarBinding[] = [],
  options: BudgetOptions = {},
): boolean {
  const access = getModelAccess(model);
  const budget = new Budget(options);
  const env = new Map<string, unknown>();
  const bindingSorts = new Map<string, string>();
  for (const b of bindings) {
    if (!b || !isVarExpr(b.variable)) {
      throw new TypeError("Invalid variable binding passed to evaluate()");
    }
    const prevSort = bindingSorts.get(b.variable.id);
    if (prevSort !== undefined && prevSort !== b.variable.sort.name) {
      throw new TypeError(
        `Conflicting bindings for variable "${b.variable.label}" with sorts "${prevSort}" and "${b.variable.sort.name}"`,
      );
    }
    const dom = access.domainForSort(b.variable.sort.name);
    if (!domainContains(dom, b.value)) {
      throw new Error(
        `Assigned value for variable "${b.variable.label}" is outside domain of sort "${b.variable.sort.name}"`,
      );
    }
    bindingSorts.set(b.variable.id, b.variable.sort.name);
    env.set(b.variable.id, b.value);
  }
  assertVariableSorts(formula, bindingSorts);
  return access.evalFormula(formula, env, budget);
}

// ── Typed Relational Queries ────────────────────────────────────────────────

/** Maps a tuple of `VarExpr` handles to the corresponding tuple of TypeScript domain value types. */
export type VarsTuple<Vars extends readonly VarExpr<any>[]> = {
  -readonly [I in keyof Vars]: Vars[I] extends VarExpr<infer T> ? T : never;
};

/** Options for `queryAssignments()`. */
export interface QueryAssignmentsOptions extends BudgetOptions {
  /** Maximum satisfying rows returned. Default: 100. */
  readonly limit?: number;
}

/**
 * Satisfying assignments found by `queryAssignments()`. The search keeps counting
 * after `limit` rows are collected, so `total` is exact even when `rows` is cut short,
 * unless the budget ran out (`exhausted`).
 */
export interface QueryAssignmentsResult<Row extends readonly unknown[] = readonly unknown[]> {
  /** Up to `limit` satisfying tuples, each ordered like the `vars` argument (a repeated variable repeats its value). */
  readonly rows: Row[];
  /** Number of satisfying assignments to the distinct query variables, including those not returned in `rows`. */
  readonly total: number;
  /** `true` when `total` exceeds `limit`. */
  readonly truncated: boolean;
  /**
   * `true` when the step or time budget ran out before the search finished. `rows`
   * and `total` then cover only the part of the search space that was visited.
   */
  readonly exhausted: boolean;
  /** Steps performed (see `BudgetOptions`). */
  readonly steps: number;
}

function flattenConjuncts(formula: Formula): Formula[] {
  const out: Formula[] = [];
  const stack: Formula[] = [formula];
  while (stack.length > 0) {
    const cur = stack.pop()!;
    if (cur && typeof cur === "object" && cur.kind === "and") {
      stack.push(cur.right, cur.left);
    } else {
      out.push(cur);
    }
  }
  return out;
}

/** One argument of a relation atom usable as a generator: a variable, or a closed term evaluated once. */
type GeneratorArg = { readonly kind: "var"; readonly id: string } | { readonly kind: "value"; readonly value: unknown };

/** A top-level conjunct `P(t₁…tₙ)` whose predicate is a stored relation and whose arguments are variables or closed terms. */
interface Generator {
  readonly relation: RelationIndex;
  readonly args: readonly GeneratorArg[];
}

/** Appends `value` to `out` unless already present by `Object.is`. */
function pushUnique(out: unknown[], seen: Set<unknown>, seenNegZero: { value: boolean }, value: unknown): void {
  if (Object.is(value, -0)) {
    if (seenNegZero.value) return;
    seenNegZero.value = true;
  } else {
    if (seen.has(value)) return;
    seen.add(value);
  }
  out.push(value);
}

/**
 * Candidate values for variable `id` drawn from the generator's tuples that agree
 * with every already-bound argument. Every value that can satisfy the atom is
 * included; the atom itself is still checked once all its variables are bound.
 */
function generatorCandidates(
  g: Generator,
  id: string,
  env: ReadonlyMap<string, unknown>,
  budget: Budget,
): unknown[] {
  const fixed: { pos: number; value: unknown }[] = [];
  const targetPositions: number[] = [];
  g.args.forEach((arg, pos) => {
    if (arg.kind === "value") fixed.push({ pos, value: arg.value });
    else if (arg.id === id) targetPositions.push(pos);
    else if (env.has(arg.id)) fixed.push({ pos, value: env.get(arg.id) });
  });

  let rows = g.relation.rows;
  for (const f of fixed) {
    const bucket = g.relation.byPosition[f.pos]!.get(f.value) ?? [];
    if (bucket.length < rows.length) rows = bucket;
  }

  const out: unknown[] = [];
  const seen = new Set<unknown>();
  const seenNegZero = { value: false };
  const first = targetPositions[0]!;
  if (rows.length === 0) budget.tick();
  for (const row of rows) {
    budget.tick();
    if (!fixed.every((f) => Object.is(row[f.pos], f.value))) continue;
    if (!targetPositions.every((p) => Object.is(row[p], row[first]))) continue;
    pushUnique(out, seen, seenNegZero, row[first]);
  }
  return out;
}

/** Rough number of candidates `g` yields for `id` once the variables in `bound` are fixed. */
function estimateCandidates(g: Generator, id: string, bound: ReadonlySet<string>): number {
  const rows = g.relation.rows.length;
  let estimate = rows;
  g.args.forEach((arg, pos) => {
    const distinct = g.relation.byPosition[pos]!.size;
    if (arg.kind === "value" || (arg.id !== id && bound.has(arg.id))) {
      estimate = Math.min(estimate, distinct === 0 ? 0 : rows / distinct);
    } else if (arg.id === id) {
      estimate = Math.min(estimate, distinct);
    }
  });
  return estimate;
}

/**
 * Backtracking search over assignments to `vars` satisfying `formula`.
 *
 * Variables are ordered greedily by estimated candidate count. A variable that
 * appears in a top-level relation atom takes its candidates from the stored
 * tuples matching the values bound so far (an index nested-loop join); any
 * other variable ranges over its sort's domain. Each top-level conjunct is
 * checked as soon as all its free variables are bound. `onRow` is called for
 * each satisfying assignment and may return `false` to stop the search.
 * `stats.tested` counts complete assignments tested, and stays accurate when a
 * budget error interrupts the search.
 */
function searchAssignments(
  vars: readonly VarExpr<any>[],
  formula: Formula,
  model: FiniteModel,
  budget: Budget,
  env: Map<string, unknown>,
  onRow: (env: ReadonlyMap<string, unknown>) => boolean | void,
  stats: { tested: number } = { tested: 0 },
): void {
  const access = getModelAccess(model);
  const conjuncts = flattenConjuncts(formula).map((sub) => ({ formula: sub, free: freeVars(sub) }));

  for (const c of conjuncts) {
    if (c.free.size === 0 && !access.evalFormula(c.formula, env, budget)) return;
  }

  const generators: Generator[] = [];
  for (const c of conjuncts) {
    const f = c.formula;
    if (f.kind !== "pred" || c.free.size === 0) continue;
    const relInfo = access.relationFor(f.name, f.args.length);
    if (!relInfo) continue;
    if (!f.args.every((t) => t.kind === "var" || freeVars(t).size === 0)) continue;
    const args = f.args.map((t, idx): GeneratorArg => {
      if (t.kind === "var") {
        if (t.sort !== relInfo.argSorts[idx]) {
          throw new TypeError(
            `Variable "${t.label ?? t.name}" has sort "${t.sort}", expected "${relInfo.argSorts[idx]}"`,
          );
        }
        return { kind: "var", id: t.name };
      }
      return { kind: "value", value: access.evalTerm(t, new Map(), budget, relInfo.argSorts[idx]) };
    });
    generators.push({ relation: relInfo.relation, args });
  }
  const generatorsFor = (id: string): Generator[] =>
    generators.filter((g) => g.args.some((a) => a.kind === "var" && a.id === id));

  const unaryScore = (id: string): number =>
    conjuncts.filter((c) => c.free.size === 1 && c.free.has(id)).length;

  // Greedy variable order: next is the variable with the fewest estimated candidates.
  const searchVars: VarExpr<any>[] = [];
  const bound = new Set<string>();
  const remaining = [...vars];
  while (remaining.length > 0) {
    let bestIdx = 0;
    let bestCost = Infinity;
    let bestScore = -1;
    remaining.forEach((v, idx) => {
      let cost = access.domainForSort(v.sort.name).elements.length;
      for (const g of generatorsFor(v.id)) cost = Math.min(cost, estimateCandidates(g, v.id, bound));
      const score = unaryScore(v.id);
      if (cost < bestCost || (cost === bestCost && score > bestScore)) {
        bestIdx = idx;
        bestCost = cost;
        bestScore = score;
      }
    });
    const [next] = remaining.splice(bestIdx, 1);
    searchVars.push(next!);
    bound.add(next!.id);
  }

  const checksAtStep: Formula[][] = searchVars.map((_, idx) => {
    const now = new Set(searchVars.slice(0, idx + 1).map((v) => v.id));
    const before = new Set(searchVars.slice(0, idx).map((v) => v.id));
    return conjuncts
      .filter((c) => c.free.size > 0 && [...c.free].every((id) => now.has(id)) && ![...c.free].every((id) => before.has(id)))
      .map((c) => c.formula);
  });
  const generatorsAtStep = searchVars.map((v) => generatorsFor(v.id));

  let stopped = false;

  const search = (depth: number): void => {
    if (depth === searchVars.length) {
      if (onRow(env) === false) stopped = true;
      return;
    }
    const targetVar = searchVars[depth]!;
    const dom = access.domainForSort(targetVar.sort.name);
    let candidates: readonly unknown[] = dom.elements;
    let fromRelation = false;
    for (const g of generatorsAtStep[depth]!) {
      if (fromRelation && candidates.length <= 1) break;
      const fromG = generatorCandidates(g, targetVar.id, env, budget);
      if (fromG.length < candidates.length || !fromRelation) {
        candidates = fromG;
        fromRelation = true;
      }
      if (candidates.length === 0) break;
    }
    const checks = checksAtStep[depth]!;
    for (const element of candidates) {
      if (fromRelation && !domainContains(dom, element)) continue;
      budget.tick();
      env.set(targetVar.id, element);
      let ok = true;
      for (const checkFormula of checks) {
        if (!access.evalFormula(checkFormula, env, budget)) {
          ok = false;
          break;
        }
      }
      if (depth === searchVars.length - 1) stats.tested++;
      if (ok) search(depth + 1);
      if (stopped) break;
    }
    env.delete(targetVar.id);
  };

  search(0);
}

/** Removes repeated variables (by id), keeping first occurrences. */
function distinctVars(vars: readonly VarExpr<any>[]): VarExpr<any>[] {
  const seen = new Set<string>();
  return vars.filter((v) => (seen.has(v.id) ? false : (seen.add(v.id), true)));
}

/**
 * Enumerates typed tuples over each variable's declared sort domain that satisfy `formula`.
 *
 * Top-level conjuncts are evaluated as soon as all their free variables are bound,
 * pruning dead branches early. When a top-level conjunct is an atom of a predicate
 * given by `FiniteModel.relation()`, its variables take candidate values from the
 * matching stored tuples, so the cost follows the size of the data rather than
 * the product of the domain sizes.
 */
export function queryAssignments<const Vars extends readonly VarExpr<any>[]>(
  vars: Vars,
  formula: Formula,
  model: FiniteModel,
  options: QueryAssignmentsOptions = {},
): QueryAssignmentsResult<VarsTuple<Vars>> {
  const access = getModelAccess(model);
  const limit = options.limit ?? 100;
  if (typeof limit !== "number" || !Number.isSafeInteger(limit) || limit < 0) {
    throw new RangeError("limit must be a non-negative safe integer");
  }
  const budget = new Budget(options);
  const querySortById = new Map<string, string>();
  for (const v of vars) {
    if (!isVarExpr(v)) throw new TypeError("queryAssignments expects an array of VarExpr handles");
    const prevSort = querySortById.get(v.id);
    if (prevSort !== undefined && prevSort !== v.sort.name) {
      throw new TypeError(`Conflicting query variable handles for "${v.label}" with sorts "${prevSort}" and "${v.sort.name}"`);
    }
    querySortById.set(v.id, v.sort.name);
    access.domainForSort(v.sort.name);
  }

  for (const fv of freeVarTerms(formula)) {
    const declaredSort = querySortById.get(fv.name);
    if (declaredSort === undefined) {
      throw new Error(`Free variable "${fv.label ?? fv.name}" in formula is missing from query variables`);
    }
    if (declaredSort !== fv.sort) {
      throw new TypeError(
        `Sort mismatch for query variable "${fv.label ?? fv.name}": formula expects "${fv.sort}", got "${declaredSort}"`,
      );
    }
  }
  assertVariableSorts(formula, querySortById);

  const rows: VarsTuple<Vars>[] = [];
  let total = 0;
  let exhausted = false;
  try {
    searchAssignments(distinctVars(vars), formula, model, budget, new Map(), (env) => {
      total++;
      if (rows.length < limit) rows.push(vars.map((v) => env.get(v.id)) as VarsTuple<Vars>);
    });
  } catch (error) {
    if (!(error instanceof BudgetExceededError)) throw error;
    exhausted = true;
  }
  return { rows, total, truncated: total > limit, exhausted, steps: budget.steps };
}

// ── Counterexample Extraction ───────────────────────────────────────────────

/** Options for `counterexamples()`. */
export interface CounterexampleOptions extends BudgetOptions {
  /** Maximum falsifying bindings returned. Default: 25. */
  readonly limit?: number;
}

/**
 * Outcome of `counterexamples()`. Witnesses bind only the sentence's leading run of
 * `∀` quantifiers; quantifiers nested deeper in the body are evaluated, not reported.
 * A sentence with no leading `∀` is evaluated once, and a failure is reported as a
 * single empty binding (`[{}]` / `[[]]`).
 */
export interface CounterexampleResult {
  /**
   * `true` when the search finished without finding a falsifying binding, `false`
   * when one was found, and `undefined` when the budget ran out first without one.
   */
  readonly holds: boolean | undefined;
  /** Number of candidate premise/domain tuples tested. */
  readonly checked: number;
  /** Falsifying witness bindings keyed by disambiguated quantifier variable display labels. */
  readonly violations: Record<string, unknown>[];
  /** Falsifying witness tuples in outermost-to-innermost universal quantifier order. */
  readonly tuples: unknown[][];
  /** `true` when more falsifying bindings exist than `limit` allowed into `violations` and `tuples`. */
  readonly truncated: boolean;
  /** `true` when the step or time budget ran out before the search finished. */
  readonly exhausted: boolean;
  /** Steps performed (see `BudgetOptions`). */
  readonly steps: number;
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
 * Premise candidates are enumerated with the same relation joins as `queryAssignments()`.
 */
export function counterexamples(
  sentence: Formula,
  model: FiniteModel,
  options: CounterexampleOptions = {},
): CounterexampleResult {
  const access = getModelAccess(model);
  const limit = options.limit ?? 25;
  if (typeof limit !== "number" || !Number.isSafeInteger(limit) || limit < 0) {
    throw new RangeError("limit must be a non-negative safe integer");
  }
  const budget = new Budget(options);
  if (freeVars(sentence).size > 0) {
    throw new Error("counterexamples expects a closed sentence; use queryAssignments for open formulas");
  }
  assertVariableSorts(sentence);

  const binders: BinderInfo[] = [];
  const seenIds = new Set<string>();
  const usedLabels = new Set<string>();
  const labelCursors = new Map<string, number>();
  let body: Formula = sentence;

  while (body.kind === "forall" && !seenIds.has(body.var)) {
    seenIds.add(body.var);
    const base = body.label ?? body.var;
    const displayLabel = !usedLabels.has(base) ? base : nextFreshName(base, usedLabels, labelCursors);
    usedLabels.add(displayLabel);
    access.domainForSort(body.sort);
    binders.push({
      id: body.var,
      sortName: body.sort,
      displayLabel,
      varExpr: makeSyntheticVarExpr(body.var, body.sort, displayLabel),
    });
    body = body.body;
  }

  const violations: Record<string, unknown>[] = [];
  const tuples: unknown[][] = [];
  let totalViolations = 0;
  let checked = 0;
  let exhausted = false;
  const negatedStats = { tested: 0 };

  const recordViolation = (env: ReadonlyMap<string, unknown>): void => {
    totalViolations++;
    if (violations.length >= limit) return;
    const record: Record<string, unknown> = {};
    const tuple: unknown[] = [];
    for (const b of binders) {
      const val = env.get(b.id);
      Object.defineProperty(record, b.displayLabel, {
        value: val,
        enumerable: true,
        configurable: true,
        writable: true,
      });
      tuple.push(val);
    }
    violations.push(record);
    tuples.push(tuple);
  };

  try {
    if (binders.length === 0) {
      const ok = access.evalFormula(sentence, new Map(), budget);
      checked = 1;
      if (!ok) recordViolation(new Map());
    } else if (body.kind === "implies") {
      const conclusion = body.right;
      const leftFree = freeVars(body.left);
      const premiseBinders = binders.filter((b) => leftFree.has(b.id));
      const unusedBinders = binders.filter((b) => !leftFree.has(b.id));
      const env = new Map<string, unknown>();

      const checkUnused = (idx: number): void => {
        if (idx === unusedBinders.length) {
          const ok = access.evalFormula(conclusion, env, budget);
          checked++;
          if (!ok) recordViolation(env);
          return;
        }
        const u = unusedBinders[idx]!;
        for (const element of access.domainForSort(u.sortName).elements) {
          budget.tick();
          env.set(u.id, element);
          checkUnused(idx + 1);
        }
        env.delete(u.id);
      };

      searchAssignments(premiseBinders.map((b) => b.varExpr), body.left, model, budget, env, () => {
        checkUnused(0);
      });
    } else {
      const negated: Formula = { kind: "not", arg: body };
      searchAssignments(binders.map((b) => b.varExpr), negated, model, budget, new Map(), recordViolation, negatedStats);
      // Every domain tuple is covered, including those a closed false conjunct rules out at once.
      checked = binders.reduce((acc, b) => acc * access.domainForSort(b.sortName).elements.length, 1);
    }
  } catch (error) {
    if (!(error instanceof BudgetExceededError)) throw error;
    exhausted = true;
    if (body.kind !== "implies" && binders.length > 0) checked = negatedStats.tested;
  }

  return {
    holds: totalViolations > 0 ? false : exhausted ? undefined : true,
    checked,
    violations,
    tuples,
    truncated: totalViolations > limit,
    exhausted,
    steps: budget.steps,
  };
}
