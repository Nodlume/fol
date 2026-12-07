import { describe, expect, it } from "vitest";
import {
  and,
  constant,
  decodeFormula,
  equals,
  eq,
  exists,
  fn,
  forall,
  iff,
  implies,
  not,
  or,
  predicate,
  signature,
  sort,
  top,
  v,
} from "./index.js";

const Person = sort("Person");
const Nat = sort("Nat");
const Human = predicate("Human", Person);
const Age = predicate("Age", Person, Nat);
const succ = fn("succ", [Nat], Nat);
const socrates = constant("socrates", Person);
const zero = constant("0", Nat);
const sig = signature({ consts: [socrates, zero], fns: [succ], preds: [Human, Age] });

const roundTrip = (value: unknown): unknown => JSON.parse(JSON.stringify(value));

describe("decodeFormula", () => {
  it("round-trips builder output through JSON", () => {
    const formulas = [
      forall(Person, "p", (p) => implies(Human(p), exists(Nat, "n", (n) => Age(p, succ(n))))),
      and(Human(socrates), not(eq(zero, succ(zero))), or(top, iff(Human(socrates), Human(socrates)))),
      Age(v(Person, "free"), zero),
    ];
    for (const f of formulas) {
      const result = decodeFormula(roundTrip(f), sig);
      expect(result.ok).toBe(true);
      if (result.ok) expect(equals(result.formula, f)).toBe(true);
    }
  });

  it("drops unknown fields and returns fresh objects", () => {
    const input = { kind: "pred", name: "Human", args: [{ kind: "fn", name: "socrates", args: [], extra: 1 }], note: "x" };
    const result = decodeFormula(input, sig);
    expect(result).toEqual({
      ok: true,
      formula: { kind: "pred", name: "Human", args: [{ kind: "fn", name: "socrates", args: [], sort: "Person" }] },
    });
    if (result.ok) expect(result.formula).not.toBe(input);

    const withoutSig = decodeFormula(input);
    expect(withoutSig).toEqual({
      ok: true,
      formula: { kind: "pred", name: "Human", args: [{ kind: "fn", name: "socrates", args: [] }] },
    });
  });

  it("reports structural problems with paths, collecting several at once", () => {
    const result = decodeFormula({
      kind: "and",
      left: { kind: "pred", name: 7, args: [{ kind: "var", name: "v1" }] },
      right: { kind: "forall", var: "v2", sort: "Person", body: { kind: "xor" } },
    });
    expect(result.ok).toBe(false);
    if (result.ok) return;
    expect(result.diagnostics.map((d) => ({ code: d.code, path: d.path }))).toEqual([
      { code: "malformed", path: ["left", "name"] },
      { code: "malformed", path: ["left", "args", 0, "sort"] },
      { code: "malformed", path: ["right", "body", "kind"] },
    ]);
  });

  it("rejects non-objects, arrays and unknown kinds at the root", () => {
    for (const input of [null, 3, "forall", [], { kind: "maybe" }, { left: {} }]) {
      const result = decodeFormula(input);
      expect(result.ok).toBe(false);
      if (!result.ok) expect(result.diagnostics[0]!.code).toBe("malformed");
    }
  });

  it("rejects input nested deeper than maxDepth, including cycles", () => {
    let deep: unknown = { kind: "true" };
    for (let i = 0; i < 50; i++) deep = { kind: "not", arg: deep };
    expect(decodeFormula(deep).ok).toBe(true);
    const shallow = decodeFormula(deep, undefined, { maxDepth: 10 });
    expect(shallow.ok).toBe(false);
    if (!shallow.ok) expect(shallow.diagnostics[0]!.message).toMatch(/deeper than 10/);

    const cyclic: Record<string, unknown> = { kind: "not" };
    cyclic.arg = cyclic;
    expect(decodeFormula(cyclic).ok).toBe(false);
  });

  it("runs check() against the signature once the shape is valid", () => {
    const result = decodeFormula({ kind: "pred", name: "Mortal", args: [] }, sig);
    expect(result).toMatchObject({ ok: false, diagnostics: [{ code: "unknown-symbol", symbol: "Mortal" }] });

    const person = { kind: "fn", name: "socrates", args: [] };
    const wrongSort = decodeFormula({ kind: "pred", name: "Age", args: [person, person] }, sig);
    expect(wrongSort).toMatchObject({ ok: false, diagnostics: [{ code: "sort-mismatch" }] });
  });

  it("reports free variables when a closed sentence is required", () => {
    const open = roundTrip(Human(v(Person, "who")));
    expect(decodeFormula(open, sig).ok).toBe(true);
    expect(decodeFormula(open, sig, { requireClosed: true })).toMatchObject({
      ok: false,
      diagnostics: [{ code: "free-variable", symbol: "who" }],
    });
  });
});
