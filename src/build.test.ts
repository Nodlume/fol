import { describe, expect, expectTypeOf, it } from "vitest";
import {
  and,
  assign,
  bottom,
  constant,
  defineModel,
  eq,
  exists,
  fn,
  forall,
  iff,
  implies,
  isExpr,
  isSort,
  isVarExpr,
  neq,
  not,
  or,
  predicate,
  print,
  queryAssignments,
  signature,
  sort,
  subst,
  substitute,
  top,
  v,
  type Expr,
  type InferSort,
  type VarExpr,
} from "./index.js";

type PersonId = "socrates" | "plato";

const Person = sort<PersonId>("Person");
const Nat = sort<number>("Nat");
const Label = sort<string>("Label");

const socrates = constant("socrates", Person);
const zero = constant("0", Nat);
const father = fn("father", [Person], Person);
const plus = fn("plus", [Nat, Nat], Nat);
const Human = predicate("Human", Person);
const Mortal = predicate("Mortal", Person);
const Age = predicate("Age", Person, Nat);
const Rain = predicate("Rain");

describe("sorts, variables, and symbol handles", () => {
  it("constructs sorts, constants, functions, and predicates as plain AST data", () => {
    expect(isSort(Person)).toBe(true);
    expect(isSort("Person")).toBe(false);
    expect(Person).toEqual({ kind: "sort", name: "Person" });

    expect(isExpr(socrates)).toBe(true);
    expect(isVarExpr(socrates)).toBe(false);
    expect(socrates.name).toBe("socrates");
    expect(socrates.sort).toBe(Person);
    expect(socrates.term).toEqual({ kind: "fn", name: "socrates", args: [], sort: "Person" });

    expect(zero.term).toEqual({ kind: "fn", name: "0", args: [], sort: "Nat" });

    const fSoc = father(socrates);
    expect(father.name).toBe("father");
    expect(father.arity).toBe(1);
    expect(father.argSorts).toEqual([Person]);
    expect(father.retSort).toBe(Person);
    expect(fSoc.sort).toBe(Person);
    expect(fSoc.term).toEqual({
      kind: "fn",
      name: "father",
      args: [socrates.term],
      sort: "Person",
    });

    expect(Age.name).toBe("Age");
    expect(Age.arity).toBe(2);
    expect(Age.argSorts).toEqual([Person, Nat]);
    expect(Age(fSoc, plus(zero, zero))).toEqual({
      kind: "pred",
      name: "Age",
      args: [
        fSoc.term,
        { kind: "fn", name: "plus", args: [zero.term, zero.term], sort: "Nat" },
      ],
    });

    expect(Rain.arity).toBe(0);
    expect(Rain()).toEqual({ kind: "pred", name: "Rain", args: [] });
  });

  it("allocates a fresh variable ID on every v() call even when labels match", () => {
    const x1 = v(Person, "x");
    const x2 = v(Person, "x");
    const unnamed = v(Nat);

    expect(isVarExpr(x1)).toBe(true);
    expect(x1.label).toBe("x");
    expect(x2.label).toBe("x");
    expect(x1.id).not.toBe(x2.id);
    expect(x1.term.name).toBe(x1.id);
    expect(x1.term.sort).toBe("Person");
    expect(unnamed.label).toBe(unnamed.id);
  });

  it("validates names, arities, and sorts at run time", () => {
    expect(() => sort("1Bad")).toThrow(/not a valid sort name/);
    expect(() => sort("forall")).toThrow(/not a valid sort name/);
    expect(() => v(Person, "9bad")).toThrow(/not a valid variable name/);
    expect(() => v(Person, "exists")).toThrow(/not a valid variable name/);

    expect(constant("/tools/unit-circle-calculator", Label).name).toBe("/tools/unit-circle-calculator");
    expect(() => constant("", Label)).toThrow(/not a valid constant name/);
    expect(() => constant("true", Label)).toThrow(/not a valid constant name/);
    expect(() => constant("bad\u0000char", Label)).toThrow(/not a valid constant name/);

    expect(() => fn("0", [Nat], Nat)).toThrow(/not a valid function name/);
    expect(() => (fn as unknown as (n: string, a: never[], r: typeof Nat) => unknown)("f", [], Nat)).toThrow(
      /at least 1 argument sort/,
    );
    expect(() => predicate("0")).toThrow(/not a valid predicate name/);

    const untypedPlus = plus as unknown as (...args: unknown[]) => unknown;
    const untypedAge = Age as unknown as (...args: unknown[]) => unknown;
    expect(() => untypedPlus(zero)).toThrow(/takes 2 arguments, got 1/);
    expect(() => untypedPlus(zero, socrates)).toThrow(/sort mismatch/);
    expect(() => untypedAge(socrates)).toThrow(/takes 2 arguments, got 1/);
    expect(() => untypedAge(zero, socrates)).toThrow(/sort mismatch/);
    expect(() => (eq as unknown as (a: unknown, b: unknown) => unknown)(socrates, zero)).toThrow(/sort mismatch/);
  });

  it("produces JSON-serialisable formulas", () => {
    const f = forall(Person, (x) => implies(Human(x), Mortal(x)));
    expect(JSON.parse(JSON.stringify(f))).toEqual(f);
  });
});

describe("signature", () => {
  it("assembles a many-sorted signature and registers referenced sorts", () => {
    const Extra = sort("Extra");
    const sig = signature({
      sorts: [Extra],
      consts: [socrates, zero],
      fns: [plus],
      preds: [Human, Age, Rain],
    });

    expect([...sig.sorts].sort()).toEqual(["Extra", "Nat", "Person"]);
    expect(sig.fns.get("socrates")).toEqual({ args: [], ret: "Person" });
    expect(sig.fns.get("0")).toEqual({ args: [], ret: "Nat" });
    expect(sig.fns.get("plus")).toEqual({ args: ["Nat", "Nat"], ret: "Nat" });
    expect(sig.preds.get("Human")).toEqual(["Person"]);
    expect(sig.preds.get("Age")).toEqual(["Person", "Nat"]);
    expect(sig.preds.get("Rain")).toEqual([]);
  });

  it("rejects duplicate symbol declarations across consts, fns, and preds", () => {
    const dupConst = constant("Human", Person);
    const dupFn = fn("Age", [Nat], Nat);
    expect(() => signature({ consts: [socrates, socrates] })).toThrow(/declared more than once/);
    expect(() => signature({ consts: [dupConst], preds: [Human] })).toThrow(/declared more than once/);
    expect(() => signature({ fns: [dupFn], preds: [Age] })).toThrow(/declared more than once/);
  });
});

describe("quantifiers and connectives", () => {
  it("supports single-variable, labeled, and multi-sorted binder tuples", () => {
    const f1 = forall(Person, (p) => Human(p));
    expect(print(f1)).toBe("forall x. Human(x)");

    const f2 = exists(Person, "person", (p) => Mortal(p));
    expect(print(f2)).toBe("exists person. Mortal(person)");

    const f3 = forall([Person, [Nat, "n"]], (p, n) => Age(p, n));
    expect(print(f3)).toBe("forall x n. Age(x, n)");

    // Default labels span x, y, z, u, v, w, x1, x2...
    const S = sort<number>("S");
    const P8 = predicate("P8", S, S, S, S, S, S, S, S);
    const many = exists([S, S, S, S, S, S, S, S], (a, b, c, d, e, f, g, h) => P8(a, b, c, d, e, f, g, h));
    expect(print(many)).toBe("exists x y z u v w x1 x2. P8(x, y, z, u, v, w, x1, x2)");
  });

  it("never shadows outer binders when nested quantifiers share the same label", () => {
    const Likes = predicate("Likes", Person, Person);
    const nested = forall(Person, "x", (x1) => forall(Person, "x", (x2) => Likes(x1, x2)));
    expect(print(nested)).toBe("forall x x1. Likes(x, x1)");
  });

  it("rejects empty binder lists and invalid variable labels", () => {
    expect(() => forall([], () => top)).toThrow(/at least one variable/);
    expect(() => forall(Person, "1x", () => top)).toThrow(/not a valid variable name/);
    expect(() => exists([[Person, "forall"]], () => top)).toThrow(/not a valid variable name/);
  });

  it("folds connectives to the left and represents disequality via negation", () => {
    const p = predicate("p")();
    const q = predicate("q")();
    const r = predicate("r")();

    expect(and()).toBe(top);
    expect(or()).toBe(bottom);
    expect(and(p)).toBe(p);
    expect(or(p)).toBe(p);
    expect(and(p, q, r)).toEqual({ kind: "and", left: { kind: "and", left: p, right: q }, right: r });
    expect(or(p, q, r)).toEqual({ kind: "or", left: { kind: "or", left: p, right: q }, right: r });
    expect(iff(p, q)).toEqual({ kind: "iff", left: p, right: q });
    expect(neq(socrates, father(socrates))).toEqual(not(eq(socrates, father(socrates))));
  });
});

describe("compile-time type safety", () => {
  it("enforces sorts, arities, NoInfer equality/substitution/assignment, model definitions, and query tuples", () => {
    expectTypeOf<InferSort<typeof Person>>().toEqualTypeOf<PersonId>();
    expectTypeOf<InferSort<typeof Nat>>().toEqualTypeOf<number>();

    const pVar = v(Person, "p");
    const nVar = v(Nat, "n");
    const lVar = v(Label, "l");

    expectTypeOf(pVar).toEqualTypeOf<VarExpr<PersonId>>();
    expectTypeOf(plus(nVar, zero)).toEqualTypeOf<Expr<number>>();
    expectTypeOf(substitute(plus(nVar, zero), [subst(nVar, zero)])).toEqualTypeOf<Expr<number>>();

    // Valid calls compile cleanly.
    Rain();
    Human(socrates);
    Age(pVar, plus(nVar, zero));
    eq(pVar, socrates);
    neq(nVar, plus(zero, nVar));
    forall([Person, [Nat, "k"]], (person, k) => {
      expectTypeOf(person).toEqualTypeOf<VarExpr<PersonId>>();
      expectTypeOf(k).toEqualTypeOf<VarExpr<number>>();
      return Age(person, k);
    });

    // Wrong arities on functions and predicates are compile errors.
    // @ts-expect-error Rain takes 0 arguments
    const _badRainArity = () => Rain(socrates);
    // @ts-expect-error father takes 1 argument
    const _badFatherArity0 = () => father();
    // @ts-expect-error father takes 1 argument
    const _badFatherArity2 = () => father(socrates, socrates);
    // @ts-expect-error plus takes 2 arguments
    const _badPlusArity1 = () => plus(zero);
    // @ts-expect-error Age takes 2 arguments
    const _badAgeArity1 = () => Age(socrates);
    // @ts-expect-error Age takes 2 arguments
    const _badAgeArity3 = () => Age(socrates, zero, zero);

    // Wrong argument sorts on functions and predicates are compile errors.
    // @ts-expect-error Nat passed where Person expected
    const _badFatherSort = () => father(zero);
    // @ts-expect-error Person passed where Nat expected
    const _badPlusSort = () => plus(zero, socrates);
    // @ts-expect-error general string sort passed where narrow PersonId union expected
    const _badHumanLabelSort = () => Human(lVar);
    // @ts-expect-error swapped (Nat, Person) instead of (Person, Nat)
    const _badAgeSwapped = () => Age(zero, socrates);

    // Terms and formulas cannot be mixed.
    // @ts-expect-error Expr is not a Formula
    const _badNotExpr = () => not(socrates);
    // @ts-expect-error Formula is not an Expr
    const _badFnFormula = () => father(Human(socrates));

    // Cross-sort eq and neq are blocked at compile time via NoInfer<T>.
    // @ts-expect-error cannot compare Person with Nat
    const _badEqPersonNat = () => eq(socrates, zero);
    // @ts-expect-error cannot compare Nat with Person
    const _badNeqNatPerson = () => neq(nVar, pVar);
    // @ts-expect-error cannot compare narrow PersonId with arbitrary string Label
    const _badEqPersonLabel = () => eq(pVar, lVar);

    // Quantifier callback arity mismatches are compile errors.
    // @ts-expect-error only 1 variable bound
    const _badForallCallbackArity = () => forall([Person], (a, b) => eq(a, b));

    // Cross-sort subst is a compile error.
    // @ts-expect-error cannot substitute Nat expression for Person variable
    const _badSubstPersonNat = () => subst(pVar, zero);
    // @ts-expect-error cannot substitute Person expression for Nat variable
    const _badSubstNatPerson = () => subst(nVar, socrates);

    // FiniteModel builder enforces constant, function, and predicate types.
    const model = defineModel()
      .domain(Person, ["socrates", "plato"])
      .domain(Nat, [0, 1, 2, 3])
      .const(socrates, "socrates")
      .const(zero, 0)
      .fn(father, (p) => p)
      .fn(plus, (a, b) => (a + b) % 4)
      .pred(Human, () => true)
      .pred(Mortal, () => true)
      .pred(Age, (p, n) => (p === "socrates" ? n === 2 : n === 1))
      .pred(Rain, () => false);

    // @ts-expect-error "aristotle" is not in PersonId
    const _badModelDomain = () => defineModel().domain(Person, ["aristotle"]);
    // @ts-expect-error "aristotle" is not assignable to PersonId
    const _badModelConstLiteral = () => model.const(socrates, "aristotle");
    // @ts-expect-error number is not assignable to PersonId constant
    const _badModelConstSort = () => model.const(socrates, 0);
    // @ts-expect-error compound Expr is not a ConstSym
    const _badModelConstExpr = () => model.const(plus(zero, zero), 0);
    // @ts-expect-error plus implementation must return number, not string
    const _badModelFnRet = () => model.fn(plus, (a, b) => `${a + b}`);
    // @ts-expect-error plus implementation has 2 parameters, not 3
    const _badModelFnArity = () => model.fn(plus, (a, b, c) => a + b + c);
    // @ts-expect-error father parameter is PersonId, not number
    const _badModelFnParam = () => model.fn(father, (n: number) => (n > 0 ? "socrates" : "plato"));
    // @ts-expect-error predicate implementation must return boolean
    const _badModelPredRet = () => model.pred(Age, (_p, n) => n);
    // @ts-expect-error Age predicate has 2 parameters, not 3
    const _badModelPredArity = () => model.pred(Age, (_p, _n, extra) => Boolean(extra));

    // Cross-sort assign is a compile error.
    assign(pVar, "plato");
    assign(nVar, 3);
    // @ts-expect-error number cannot be assigned to Person variable
    const _badAssignSort = () => assign(pVar, 2);
    // @ts-expect-error "aristotle" is not in PersonId
    const _badAssignUnion = () => assign(pVar, "aristotle");

    // queryAssignments infers exact tuple types per variable slot.
    const res = queryAssignments([pVar, nVar], Age(pVar, nVar), model);
    expectTypeOf(res.rows).toEqualTypeOf<[PersonId, number][]>();
    expect(res.rows).toEqual([
      ["socrates", 2],
      ["plato", 1],
    ]);

    const emptyVarsRes = queryAssignments([], Human(socrates), model);
    expectTypeOf(emptyVarsRes.rows).toEqualTypeOf<[][]>();
    expect(emptyVarsRes.rows).toEqual([[]]);

    expect([
      _badRainArity,
      _badFatherArity0,
      _badFatherArity2,
      _badPlusArity1,
      _badAgeArity1,
      _badAgeArity3,
      _badFatherSort,
      _badPlusSort,
      _badHumanLabelSort,
      _badAgeSwapped,
      _badNotExpr,
      _badFnFormula,
      _badEqPersonNat,
      _badNeqNatPerson,
      _badEqPersonLabel,
      _badForallCallbackArity,
      _badSubstPersonNat,
      _badSubstNatPerson,
      _badModelDomain,
      _badModelConstLiteral,
      _badModelConstSort,
      _badModelConstExpr,
      _badModelFnRet,
      _badModelFnArity,
      _badModelFnParam,
      _badModelPredRet,
      _badModelPredArity,
      _badAssignSort,
      _badAssignUnion,
    ]).toHaveLength(29);
  });
});
