import { describe, expect, it } from "vitest";
import {
  BudgetExceededError,
  and,
  assign,
  check,
  constant,
  counterexamples,
  decodeFormula,
  defineModel,
  eq,
  equals,
  evaluate,
  fn,
  forall,
  freeVars,
  isConstantName,
  key,
  neq,
  or,
  predicate,
  print,
  queryAssignments,
  signature,
  sort,
  substitute,
  top,
  tptpProblem,
  v,
  type Formula,
  type Term,
} from "./index.js";

describe("fol security regressions", () => {
  it("relativizes multi-sorted TPTP problems, quotes leading-zero numerals, and rejects open free variables (F-01 / tptp-sorts)", () => {
    const Two = sort<string>("Two");
    const Three = sort<string>("Three");
    const t0 = constant("t0", Two);
    const t1 = constant("t1", Two);
    const c1 = constant("c1", Three);
    const c2 = constant("c2", Three);
    const c3 = constant("c3", Three);
    const leadZero = constant("00", Three);
    const zero = constant("0", Three);

    // Distinct leading-zero numeral constants do not collapse in TPTP output
    expect(print(neq(zero, leadZero), { style: "tptp" })).toBe("0 != '00'");

    // Direct disequality under quantifier is parenthesized in TPTP
    expect(print(forall(Two, "x", (x) => neq(x, t0)), { style: "tptp" })).toBe("! [X] : (X != t0)");

    // Open formula in tptpProblem is rejected instead of emitting unbound TPTP variables
    const freeX = v(Two, "x");
    expect(() => tptpProblem({ axioms: [eq(freeX, t0)] })).toThrow(/closed sentences|free variable/i);

    // Multi-sorted problem with cardinality-2 sort Two and 3 distinct constants in sort Three
    // emits sort-guard predicates so sorts are not collapsed into a single domain
    const problem = tptpProblem({
      axioms: [
        forall(Two, "x", (x) => or(eq(x, t0), eq(x, t1))),
        and(neq(c1, c2), neq(c1, c3), neq(c2, c3)),
      ],
    });
    expect(problem).toContain("s_two(t0)");
    expect(problem).toContain("s_three(c1)");
    expect(problem).toContain("s_two(X) =>");
  });

  it("escapes LaTeX backslashes and active characters in single pass for both quoted constants and raw AST names (F-01 / latex-raw)", () => {
    const S = sort("S");
    const P = predicate("P", S);
    const tricky = constant('a\\b"c{d}#e$f%g&h_i~j^k', S);
    const rendered = print(P(tricky), { style: "latex" });
    expect(rendered).toContain("\\textbackslash{}");
    expect(rendered).not.toContain("\\textbackslash\\{");
    expect(rendered).toContain("\\textquotedbl{}");

    // Raw AST predicate with active TeX characters cannot inject unescaped braces/commands
    const rawPred: Formula = {
      kind: "pred",
      name: "bad}\\input{/etc/passwd",
      args: [],
    };
    const rawLatex = print(rawPred, { style: "latex" });
    expect(rawLatex).not.toContain("\\input{");
    expect(rawLatex).toContain("\\textbackslash{}input\\{");
  });

  it("prevents variable display names from colliding with constant symbols on initial binding (display-constant)", () => {
    const S = sort("S");
    const a = constant("a", S);
    const formula = forall(S, "a", (x) => eq(x, a));
    expect(print(formula)).toBe("forall a1. a1 = a");

    const freeA = v(S, "a");
    expect(print(eq(freeA, a))).toBe("a1 = a");
  });

  it("rejects C1, line-separator, and bidi override characters in constant names and escapes them in raw AST printing (display-controls)", () => {
    const S = sort("S");
    for (const bad of ["a\u0085b", "a\u2028b", "a\u2029b", "a\u202eb", "a\u2066b", "a\u200fb", "a\u061cb"]) {
      expect(isConstantName(bad)).toBe(false);
      expect(() => constant(bad, S)).toThrow(/not a valid constant name/);
    }

    const rawConst: Term = { kind: "fn", name: "safe\u202e\u2028evil", args: [] };
    const rawEq: Formula = { kind: "eq", left: rawConst, right: rawConst };
    for (const style of ["ascii", "unicode", "latex", "tptp"] as const) {
      const out = print(rawEq, { style });
      expect(out).not.toContain("\u202e");
      expect(out).not.toContain("\u2028");
    }
  });

  it("disambiguates thousands of identically labeled variables in linear time (naming-work)", () => {
    const S = sort("S");
    const P = predicate("P", S, S);
    let f: Formula = top;
    const count = 1_500;
    const vars = Array.from({ length: count }, () => v(S, "x"));
    for (let i = 0; i < count - 1; i++) {
      f = and(f, P(vars[i]!, vars[i + 1]!));
    }
    const start = performance.now();
    const ascii = print(f, { style: "ascii" });
    const tptp = print(f, { style: "tptp" });
    expect(performance.now() - start).toBeLessThan(1000);
    expect(ascii).toContain("x1499");
    expect(tptp).toContain("X_1499");
  });

  it("bounds shared-DAG decoding, Symbol kinds, and diagnostic counts in decodeFormula (F-02 / graph-decoding / diagnostic-bounds)", () => {
    // Symbol kind never throws TypeError in String(kind)
    const symKind = decodeFormula({ kind: Symbol("bad") });
    expect(symKind.ok).toBe(false);

    // Shared DAG of depth 35 has 2^35 tree paths, but maxNodes aborts immediately
    let dag: unknown = { kind: "true" };
    for (let i = 0; i < 35; i++) {
      dag = { kind: "and", left: dag, right: dag };
    }
    const t0 = performance.now();
    const dagRes = decodeFormula(dag, undefined, { maxNodes: 500 });
    expect(dagRes.ok).toBe(false);
    expect(performance.now() - t0).toBeLessThan(200);

    // Huge malformed array respects maxDiagnostics cap
    const badArgs = Array.from({ length: 5_000 }, () => 42);
    const capped = decodeFormula({ kind: "pred", name: "P", args: badArgs }, undefined, { maxDiagnostics: 10 });
    expect(capped.ok).toBe(false);
    if (!capped.ok) {
      expect(capped.diagnostics.length).toBeLessThanOrEqual(10);
    }

    expect(() => decodeFormula({ kind: "true" }, undefined, { maxDepth: -1 })).toThrow(RangeError);
    expect(() => decodeFormula({ kind: "true" }, undefined, { maxNodes: 0 })).toThrow(RangeError);
    expect(() => decodeFormula({ kind: "true" }, undefined, { maxDiagnostics: 0 })).toThrow(RangeError);
  });

  it("rejects malformed formula/term kinds across ops, printers, and evaluator (F-02 / malformed-kind)", () => {
    const bogusFormula = { kind: "xor", left: top, right: top } as unknown as Formula;
    expect(() => freeVars(bogusFormula)).toThrow(TypeError);
    expect(() => equals(bogusFormula, bogusFormula)).toThrow(TypeError);
    expect(() => key(bogusFormula)).toThrow(TypeError);
    expect(() => substitute(bogusFormula, new Map())).toThrow(TypeError);
    expect(() => print(bogusFormula)).toThrow(TypeError);
    expect(() => evaluate(bogusFormula, defineModel())).toThrow(TypeError);
    expect(check(bogusFormula)[0]?.code).toBe("malformed");
  });

  it("guards __proto__ quantifier labels in counterexamples() violations (F-03 / witness-key)", () => {
    const S = sort<number>("S");
    const P = predicate("P", S);
    const model = defineModel()
      .domain(S, [1])
      .pred(P, () => false);

    const sentence = forall(S, "__proto__", (x) => P(x));
    const report = counterexamples(sentence, model);
    expect(report.holds).toBe(false);
    expect(Object.prototype.hasOwnProperty.call(report.violations[0], "__proto__")).toBe(true);
    expect(report.violations[0]!["__proto__"]).toBe(1);
    expect(Object.getPrototypeOf(report.violations[0])).toBe(Object.prototype);
  });

  it("meters nested term evaluation & relation scans under Budget and rejects Infinity timeoutMs (F-04 / evaluation-budget)", () => {
    const S = sort<number>("S");
    const stepFn = fn("stepFn", [S], S);
    const model = defineModel()
      .domain(S, [0, 1])
      .fn(stepFn, (n) => n);

    expect(() => evaluate(top, model, [], { timeoutMs: Infinity })).toThrow(RangeError);
    expect(() => queryAssignments([], top, model, { limit: -1 })).toThrow(RangeError);
    expect(() => counterexamples(top, model, { limit: 1.5 })).toThrow(RangeError);

    const zero = constant("0", S);
    let deepTerm = zero as ReturnType<typeof stepFn>;
    for (let i = 0; i < 200; i++) deepTerm = stepFn(deepTerm);
    const atom = eq(deepTerm, zero);
    expect(() => evaluate(atom, model.const(zero, 0), [], { maxSteps: 50 })).toThrow(BudgetExceededError);

    // Sub-256-row relation candidate scan still charges budget immediately (including 0-step budget)
    const R = predicate("R", S, S);
    const relModel = defineModel()
      .domain(S, Array.from({ length: 50 }, (_, i) => i))
      .relation(R, Array.from({ length: 40 }, (_, i) => [i, i + 1] as const));
    const [qx, qy] = [v(S, "qx"), v(S, "qy")];
    const zeroBudget = queryAssignments([qx, qy], R(qx, qy), relModel, { maxSteps: 0 });
    expect(zeroBudget.exhausted).toBe(true);
    expect(zeroBudget.total).toBe(0);

    const tinyBudget = queryAssignments([qx, qy], R(qx, qy), relModel, { maxSteps: 10 });
    expect(tinyBudget.exhausted).toBe(true);
    expect(tinyBudget.steps).toBe(10);
  });

  it("evaluates multi-sorted Herbrand constants on decodeFormula() JSON ASTs where Fn.sort is omitted", () => {
    const Person = sort<string>("Person");
    const City = sort<string>("City");
    const socrates = constant("socrates", Person);
    const athens = constant("athens", City);
    const LivesIn = predicate("LivesIn", Person, City);
    const sig = signature({ sorts: [Person, City], consts: [socrates, athens], preds: [LivesIn] });

    const decoded = decodeFormula(
      {
        kind: "pred",
        name: "LivesIn",
        args: [
          { kind: "fn", name: "socrates", args: [] },
          { kind: "fn", name: "athens", args: [] },
        ],
      },
      sig,
    );
    expect(decoded.ok).toBe(true);
    if (!decoded.ok) return;

    const model = defineModel()
      .domain(Person, ["socrates", "plato"])
      .domain(City, ["athens"])
      .relation(LivesIn, [["socrates", "athens"]]);

    expect(evaluate(decoded.formula, model)).toBe(true);

    const cVar = v(City, "c");
    const qDecoded = decodeFormula(
      {
        kind: "pred",
        name: "LivesIn",
        args: [
          { kind: "fn", name: "socrates", args: [] },
          { kind: "var", name: cVar.id, sort: "City", label: "c" },
        ],
      },
      sig,
    );
    expect(qDecoded.ok).toBe(true);
    if (!qDecoded.ok) return;
    expect(queryAssignments([cVar], qDecoded.formula, model).rows).toEqual([["athens"]]);
  });

  it("rejects mismatched free/bound variable sorts in evaluate and queryAssignments (environment-sort)", () => {
    const User = sort<string>("User");
    const Admin = sort<string>("Admin");
    const CanDelete = predicate("CanDelete", Admin);
    const model = defineModel()
      .domain(User, ["guest"])
      .domain(Admin, ["root"])
      .pred(CanDelete, () => true);

    const guestVar = v(User, "u");
    // Spoofed AST using guestVar.id ("v...") but claiming sort "Admin"
    const spoofedFormula: Formula = {
      kind: "pred",
      name: "CanDelete",
      args: [{ kind: "var", name: guestVar.id, sort: "Admin", label: "u" }],
    };

    expect(() => evaluate(spoofedFormula, model, [assign(guestVar, "guest")])).toThrow(TypeError);
    expect(() => queryAssignments([guestVar], spoofedFormula, model)).toThrow(TypeError);
  });

  it("snapshots mutable/reused tuple buffers during FiniteModel.relation() iteration (relation-snapshot)", () => {
    const S = sort<number>("S");
    const Edge = predicate("Edge", S, S);
    const sharedBuf: [number, number] = [0, 0];
    const streamingRows: Iterable<[number, number]> = {
      *[Symbol.iterator]() {
        sharedBuf[0] = 1;
        sharedBuf[1] = 2;
        yield sharedBuf;
        sharedBuf[0] = 2;
        sharedBuf[1] = 3;
        yield sharedBuf;
      },
    };

    const model = defineModel().domain(S, [1, 2, 3]).relation(Edge, streamingRows);
    sharedBuf[0] = 3;
    sharedBuf[1] = 3;

    const [x, y] = [v(S, "x"), v(S, "y")];
    const res = queryAssignments([x, y], Edge(x, y), model);
    expect(res.rows).toEqual([
      [1, 2],
      [2, 3],
    ]);
  });

  it("hides FiniteModel private helpers and freezes Signature collections (F-05)", () => {
    const S = sort<number>("S");
    const model = defineModel().domain(S, [1]);
    expect("_evalFormula" in (model as unknown as Record<string, unknown>)).toBe(false);
    expect("_domainForSort" in (model as unknown as Record<string, unknown>)).toBe(false);

    const sig = signature({ sorts: [S] });
    expect(Object.isFrozen(sig)).toBe(true);
    expect("add" in (sig.sorts as unknown as Record<string, unknown>)).toBe(false);
  });

  it("populates omitted Fn.sort from Signature in decodeFormula, evaluates eq() Herbrand constants, and handles 12k-deep connectives iteratively (F-02 / F-05)", () => {
    const Person = sort<string>("Person");
    const City = sort<string>("City");
    const socrates = constant("socrates", Person);
    const athens = constant("athens", City);
    const LivesIn = predicate("LivesIn", Person, City);
    const sig = signature({ sorts: [Person, City], consts: [socrates, athens], preds: [LivesIn] });

    const decoded = decodeFormula(
      {
        kind: "and",
        left: { kind: "pred", name: "LivesIn", args: [{ kind: "fn", name: "socrates", args: [] }, { kind: "fn", name: "athens", args: [] }] },
        right: { kind: "eq", left: { kind: "fn", name: "socrates", args: [] }, right: { kind: "fn", name: "socrates", args: [] } },
      },
      sig,
    );
    expect(decoded.ok).toBe(true);
    if (!decoded.ok) return;
    expect(equals(decoded.formula, and(LivesIn(socrates, athens), eq(socrates, socrates)))).toBe(true);

    const model = defineModel()
      .domain(Person, ["socrates"])
      .domain(City, ["athens"])
      .relation(LivesIn, [["socrates", "athens"]]);
    expect(evaluate(decoded.formula, model)).toBe(true);

    // Map-based substitute() enforces sort compatibility on decoded Fn constants
    const cityVar = v(City, "c");
    if (decoded.formula.kind !== "and" || decoded.formula.right.kind !== "eq") {
      throw new Error("expected decoded conjunction with equality");
    }
    const rightEq = decoded.formula.right;
    expect(() => substitute(LivesIn(socrates, cityVar), new Map([[cityVar.id, rightEq.left]]))).toThrow(TypeError);

    // 12,000-deep left-skewed conjunctions & negations run without RangeError across ops, print, and evaluate
    const deepAnd = and(...Array.from({ length: 12_000 }, () => top));
    expect(freeVars(deepAnd).size).toBe(0);
    expect(equals(deepAnd, deepAnd)).toBe(true);
    expect(key(deepAnd).length).toBeGreaterThan(12_000);
    expect(check(deepAnd)).toEqual([]);
    expect(substitute(deepAnd, new Map())).toBe(deepAnd);
    expect(print(deepAnd)).toContain("true & true");
    expect(print(deepAnd, { style: "tptp" })).toContain("$true & $true");
    expect(evaluate(deepAnd, defineModel())).toBe(true);
  });

  it("rejects cross-sentence predicate/equality sort mismatches in tptpProblem() and cross-sort evaluation on overlapping domains", () => {
    const User = sort<string>("User");
    const Admin = sort<string>("Admin");
    const userAlice = constant("user_alice", User);
    const adminAlice = constant("admin_alice", Admin);
    const CanDelete = predicate("CanDelete", Admin);

    // Cross-sentence predicate sort mismatch without explicit Signature must throw in tptpProblem()
    expect(() =>
      tptpProblem({
        axioms: [{ kind: "pred", name: "CanDelete", args: [adminAlice.term] }],
        conjecture: { kind: "pred", name: "CanDelete", args: [userAlice.term] },
      }),
    ).toThrow(/conflicting sorts/);

    // Cross-sentence equality sort mismatch via inferred fnDecls sort must throw in tptpProblem()
    expect(() =>
      tptpProblem({
        axioms: [{ kind: "pred", name: "CanDelete", args: [adminAlice.term] }],
        conjecture: {
          kind: "eq",
          left: { kind: "fn", name: "admin_alice", args: [] },
          right: userAlice.term,
        },
      }),
    ).toThrow(/incompatible sorts/);

    // Overlapping JS runtime domains ("alice" in both User and Admin) must still reject cross-sort raw ASTs
    const overlapping = defineModel()
      .domain(User, ["alice", "bob"])
      .domain(Admin, ["alice"])
      .const(userAlice, "alice")
      .const(adminAlice, "alice")
      .relation(CanDelete, [["alice"]]);

    expect(() =>
      evaluate({ kind: "pred", name: "CanDelete", args: [userAlice.term] }, overlapping),
    ).toThrow(TypeError);
    expect(() =>
      evaluate({ kind: "eq", left: userAlice.term, right: adminAlice.term }, overlapping),
    ).toThrow(TypeError);
    const uVar = v(User, "u");
    expect(() =>
      queryAssignments(
        [uVar],
        { kind: "pred", name: "CanDelete", args: [uVar.term] },
        overlapping,
      ),
    ).toThrow(TypeError);
  });
});
