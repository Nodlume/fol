import { describe, expect, it } from "vitest";
import {
  RESERVED_WORDS,
  alphaEquals,
  and,
  check,
  constant,
  eq,
  equals,
  exists,
  fn,
  forall,
  freeVarTerms,
  freeVars,
  freshName,
  implies,
  isClosed,
  isConstantName,
  isIdentifier,
  isNumeral,
  isTerm,
  key,
  needsConstantQuotes,
  predicate,
  print,
  signature,
  sort,
  subst,
  substitute,
  toNode,
  top,
  v,
  type Formula,
  type Term,
} from "./index.js";

const Person = sort<"a" | "b">("Person");
const Nat = sort<number>("Nat");

const a = constant("a", Person);
const b = constant("b", Person);
const zero = constant("0", Nat);
const f = fn("f", [Person], Person);
const g = fn("g", [Person, Person], Person);
const P = predicate("P", Person);
const R = predicate("R", Person, Person);
const R3 = predicate("R3", Person, Person, Person);

describe("freeVars, freeVarTerms, and isClosed", () => {
  it("collects free variables in first-occurrence order without duplicates", () => {
    const x = v(Person, "x");
    const y = v(Person, "y");
    const z = v(Person, "z");

    const formula = and(R(y, x), R(x, y), forall(Person, "x", (bound) => R(bound, z)));
    expect([...freeVars(formula)]).toEqual([y.id, x.id, z.id]);
    expect(freeVarTerms(formula)).toEqual([y.term, x.term, z.term]);
  });

  it("accepts Expr, Term, and Formula inputs", () => {
    const x = v(Person, "x");
    const y = v(Person, "y");
    const compound = g(x, f(y));

    expect(toNode(compound)).toBe(compound.term);
    expect(isTerm(compound.term)).toBe(true);
    expect(isTerm(P(x))).toBe(false);
    expect([...freeVars(compound)]).toEqual([x.id, y.id]);
    expect(freeVarTerms(compound.term)).toEqual([x.term, y.term]);
  });

  it("distinguishes closed sentences from open formulas", () => {
    const x = v(Person, "x");
    expect(isClosed(forall(Person, (bound) => R(bound, a)))).toBe(true);
    expect(isClosed(P(x))).toBe(false);
  });
});

describe("subst and substitute", () => {
  it("replaces free variables simultaneously in Expr, Term, and Formula nodes", () => {
    const x = v(Person, "x");
    const y = v(Person, "y");

    const swappedExpr = substitute(g(x, y), [subst(x, y), subst(y, x)]);
    expect(swappedExpr.sort).toBe(Person);
    expect(swappedExpr.term).toEqual(g(y, x).term);

    const swappedFormula = substitute(R(x, y), [subst(x, y), subst(y, x)]);
    expect(swappedFormula).toEqual(R(y, x));

    const viaMap = substitute(P(x).args[0]!, new Map<string, Term>([[x.id, a.term]]));
    expect(viaMap).toEqual(a.term);
  });

  it("never captures variables across nested binders sharing human labels", () => {
    const x = v(Person, "x");
    const y = v(Person, "y");
    const y1 = v(Person, "y1");
    const y2 = v(Person, "y2");

    const formula = exists(Person, "y", (bound) => R3(x, bound, y1));
    const result = substitute(formula, [subst(x, g(y, y2))]);
    expect(print(result)).toBe("exists y3. R3(g(y, y2), y3, y1)");
    expect([...freeVars(result)]).toEqual([y.id, y2.id, y1.id]);
  });

  it("handles raw AST capture avoidance and shadowed variable IDs", () => {
    const x = v(Person, "x");
    const y = v(Person, "y");

    // Hand-constructed quantifier binding the exact ID of `y` while `y` is substituted in for `x`.
    const handBuiltCapture: Formula = {
      kind: "exists",
      var: y.id,
      sort: "Person",
      label: "y",
      body: R(x, y),
    };
    const capturedSafe = substitute(handBuiltCapture, [subst(x, y)]);
    expect([...freeVars(capturedSafe)]).toEqual([y.id]);
    expect(print(capturedSafe)).toBe("exists y1. R(y, y1)");

    // Hand-constructed quantifier re-binding `x.id`: inner occurrence of `x` is bound and untouched.
    const handBuiltShadow: Formula = {
      kind: "and",
      left: P(x),
      right: { kind: "forall", var: x.id, sort: "Person", label: "x", body: P(x) },
    };
    const shadowSub = substitute(handBuiltShadow, [subst(x, a)]);
    expect(print(shadowSub)).toBe("P(a) & forall x. P(x)");
  });

  it("preserves object identity when nothing changes and rejects cross-sort substitutions", () => {
    const x = v(Person, "x");
    const y = v(Person, "y");
    const closed = exists(Person, "z", (z) => P(z));
    const open = P(x);

    expect(substitute(open, [])).toBe(open);
    expect(substitute(closed, [subst(x, y)])).toBe(closed);

    expect(() => (subst as unknown as (v1: unknown, r1: unknown) => unknown)(x, zero)).toThrow(/sort mismatch/);
    expect(() => substitute(P(x), new Map<string, Term>([[x.id, zero.term]]))).toThrow(/sort mismatch/);
  });
});

describe("equals, alphaEquals, and key", () => {
  it("distinguishes structural equality from alpha-equivalence", () => {
    const f1 = forall(Person, "x", (x) => exists(Person, "y", (y) => R(x, y)));
    const f2 = forall(Person, "u", (u) => exists(Person, "w", (w) => R(u, w)));

    expect(equals(f1, f1)).toBe(true);
    expect(equals(JSON.parse(JSON.stringify(f1)) as Formula, f1)).toBe(true);
    expect(equals(f1, f2)).toBe(false);
    expect(alphaEquals(f1, f2)).toBe(true);
    expect(key(f1)).toBe(key(f2));
  });

  it("distinguishes quantifiers over different sorts in key and alphaEquals", () => {
    const reflPerson = forall(Person, (x) => eq(x, x));
    const reflNat = forall(Nat, (x) => eq(x, x));
    expect(alphaEquals(reflPerson, reflNat)).toBe(false);
    expect(key(reflPerson)).not.toBe(key(reflNat));

    const vacuousPerson = forall(Person, () => top);
    const vacuousNat = forall(Nat, () => top);
    expect(alphaEquals(vacuousPerson, vacuousNat)).toBe(false);
  });

  it("distinguishes binder order, free variables, constants, and nested same-label binders", () => {
    const x = v(Person, "x");
    const y = v(Person, "y");

    expect(
      alphaEquals(
        forall([Person, Person], (u, w) => R(u, w)),
        forall([Person, Person], (u, w) => R(w, u)),
      ),
    ).toBe(false);

    const nestedSameLabel = forall(Person, "x", (x1) => forall(Person, "x", (x2) => R(x1, x2)));
    const nestedDistinctLabel = forall(Person, "u", (u) => forall(Person, "w", (w) => R(u, w)));
    const nestedSelf = forall(Person, "x", (_x1) => forall(Person, "x", (x2) => R(x2, x2)));

    expect(alphaEquals(nestedSameLabel, nestedDistinctLabel)).toBe(true);
    expect(alphaEquals(nestedSameLabel, nestedSelf)).toBe(false);
    expect(alphaEquals(P(x), P(y))).toBe(false);
    expect(alphaEquals(P(x), P(a))).toBe(false);
    expect(equals(g(x, a), g(x, a))).toBe(true);
    expect(equals(g(x, a), g(x, b))).toBe(false);

    const dedup = new Set([
      key(forall(Person, "x", (u) => P(u))),
      key(forall(Person, "y", (u) => P(u))),
      key(forall(Nat, "x", (n) => eq(n, n))),
    ]);
    expect(dedup.size).toBe(2);
  });
});

describe("check", () => {
  const sig = signature({
    consts: [a, zero],
    fns: [f],
    preds: [P, R],
  });

  it("accepts a well-sorted formula", () => {
    const wellFormed = forall(Person, (x) => implies(R(x, f(a)), P(x)));
    expect(check(wellFormed, sig)).toEqual([]);
  });

  it("reports unknown-symbol, unknown-sort, wrong-kind, arity-mismatch, and sort-mismatch", () => {
    const badFormula: Formula = and(
      { kind: "pred", name: "R", args: [a.term] },
      { kind: "pred", name: "UnknownPred", args: [{ kind: "fn", name: "unknownFn", args: [b.term] }] },
      { kind: "pred", name: "f", args: [a.term] },
      { kind: "pred", name: "P", args: [{ kind: "fn", name: "P", args: [a.term] }] },
      { kind: "pred", name: "P", args: [zero.term] },
      { kind: "eq", left: a.term, right: zero.term },
      {
        kind: "forall",
        var: "v_ghost",
        sort: "GhostSort",
        body: { kind: "pred", name: "P", args: [{ kind: "var", name: "v_ghost", sort: "Person" }] },
      },
    );

    expect(check(badFormula, sig).map((d) => [d.code, d.symbol])).toEqual([
      ["arity-mismatch", "R"],
      ["unknown-symbol", "UnknownPred"],
      ["unknown-symbol", "unknownFn"],
      ["unknown-symbol", "b"],
      ["wrong-kind", "f"],
      ["wrong-kind", "P"],
      ["sort-mismatch", "P"],
      ["sort-mismatch", "="],
      ["unknown-sort", "GhostSort"],
      ["sort-mismatch", "v_ghost"],
    ]);
  });

  it("reports invalid names and sort mismatches even without a signature, once per symbol", () => {
    const malformed: Formula = and(
      { kind: "pred", name: "has space", args: [{ kind: "fn", name: "forall", args: [] }] },
      { kind: "pred", name: "has space", args: [] },
      {
        kind: "forall",
        var: "9bad",
        sort: "1BadSort",
        body: { kind: "eq", left: a.term, right: zero.term },
      },
    );

    expect(check(malformed).map((d) => [d.code, d.symbol])).toEqual([
      ["invalid-name", "has space"],
      ["invalid-name", "forall"],
      ["invalid-name", "9bad"],
      ["invalid-name", "1BadSort"],
      ["sort-mismatch", "="],
    ]);
  });
});

describe("names", () => {
  it("validates identifiers, numerals, constant names, and freshName", () => {
    expect(["x", "x'", "_tmp", "is_human", "X1", "α"].every(isIdentifier)).toBe(true);
    expect(["1x", "", "a b", "a-b", "forall", "true", "'x"].some(isIdentifier)).toBe(false);
    expect(RESERVED_WORDS.has("implies")).toBe(true);

    expect(isNumeral("0")).toBe(true);
    expect(isNumeral("42")).toBe(true);
    expect(isNumeral("x1")).toBe(false);

    expect(isConstantName("/tools/calc")).toBe(true);
    expect(needsConstantQuotes("/tools/calc")).toBe(true);
    expect(needsConstantQuotes("42")).toBe(false);
    expect(needsConstantQuotes("socrates")).toBe(false);

    expect(freshName("x", new Set(["x"]))).toBe("x1");
    expect(freshName("x1", new Set(["x1", "x2"]))).toBe("x3");
  });
});
