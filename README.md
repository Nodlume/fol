# @quokkaquery/fol

> Built and maintained by [QuokkaQuery](https://quokkaquery.com). Source on [GitHub](https://github.com/Nodlume/fol).

**Strongly typed many-sorted first-order logic** in TypeScript. Declare named domain sorts (`sort<T>`), typed constants, functions, predicates, and logic variables directly in TypeScript; construct JSON-serialisable formulas with compile-time sort and arity enforcement; render in ASCII, Unicode, LaTeX, or TPTP; and evaluate sentences, relational queries, and counterexamples over typed finite models. Zero string parsing and zero runtime dependencies.

- **Compile-time sort & arity safety**: phantom-typed domain sorts (`sort<'socrates' | 'plato'>('Person')`, `sort<number>('Nat')`), covariant `Expr<out T>` terms, arity- and sort-checked `fn` / `predicate` handles, `NoInfer`-guarded `eq` / `neq` / `subst` / `assign`, and exact tuple types from `queryAssignments`.
- **Capture-free variables by construction**: every `v(...)`, `forall(...)`, and `exists(...)` binder allocates a fresh variable identifier (`v1`, `v2`, ...) paired with a human display label, eliminating accidental variable shadowing while printers automatically disambiguate overlapping labels (`x`, `x1`, ...).
- **Four output styles**: `print` renders minimal-parenthesis ASCII, Unicode (`∀`, `∃`, `∧`, `∨`, `→`, `↔`, `≠`), LaTeX math mode, and TPTP FOF (`tptpProblem`) for external provers such as Vampire or E.
- **Core syntactic operations**: `freeVars`, `freeVarTerms`, `isClosed`, simultaneous capture-avoiding `substitute`, structural `equals`, sort-sensitive `alphaEquals` / `key`, and static signature + sort validation (`check`).
- **Typed finite-model evaluation**: fluent `defineModel()` over real TypeScript values (`number`, literal unions, strings, booleans, object references via `Object.is`), `evaluate`, relational `queryAssignments` with early conjunct pruning, and `counterexamples` witness extraction.
- **Indexed relations**: give a predicate as a list of tuples with `.relation(P, tuples)` and queries join on the stored tuples, so cost follows the size of the data instead of growing as domainᵏ for k variables.
- **Bounded evaluation**: `{ maxSteps, timeoutMs }` on `evaluate`, `queryAssignments` and `counterexamples` puts a hard ceiling on the work done for an untrusted or expensive formula.
- **Safe decoding**: `decodeFormula(json, signature)` turns untyped data into a validated `Formula` or a list of diagnostics with paths.

## Install

```bash
npm install @quokkaquery/fol
```

## Quick start

```ts
import {
  sort, constant, fn, predicate, signature,
  forall, exists, implies, and, eq,
  print, tptpProblem,
  defineModel, evaluate, queryAssignments, counterexamples, v,
  decodeFormula,
} from "@quokkaquery/fol";

type PersonId = "socrates" | "plato";

const Person = sort<PersonId>("Person");
const Nat = sort<number>("Nat");

const socrates = constant("socrates", Person);
const two = constant("2", Nat);
const plus = fn("plus", [Nat, Nat], Nat);

const Human = predicate("Human", Person);
const Mortal = predicate("Mortal", Person);
const Age = predicate("Age", Person, Nat);

// Compile-time sort and arity checking:
// Human(socrates, socrates); // TS error: expected 1 argument, got 2
// eq(socrates, two);         // TS error: cannot compare Person with Nat

const rule = forall(Person, "p", (p) => implies(Human(p), Mortal(p)));

print(rule);                        // "forall p. Human(p) -> Mortal(p)"
print(rule, { style: "unicode" });  // "∀p. Human(p) → Mortal(p)"
print(rule, { style: "latex" });    // "\\forall p.\\, \\mathit{Human}(p) \\rightarrow \\mathit{Mortal}(p)"

// Export to external automated theorem provers (Vampire, E):
const fof = tptpProblem({
  axioms: [rule, Human(socrates)],
  conjecture: Mortal(socrates),
});

// Evaluate over a strongly typed multi-sorted finite model:
const model = defineModel()
  .domain(Person, ["socrates", "plato"])
  .domain(Nat, [0, 1, 2, 3])
  .const(socrates, "socrates")
  .const(two, 2)
  .fn(plus, (a, b) => (a + b) % 4)
  .pred(Human, () => true)
  .pred(Mortal, () => true)
  .pred(Age, (p, n) => (p === "socrates" ? n === 2 : n === 1));

evaluate(rule, model); // true

// Query open formulas with exact TypeScript tuple types:
const p = v(Person, "p");
const n = v(Nat, "n");
const result = queryAssignments([p, n], Age(p, n), model);
// result.rows: [PersonId, number][] -> [["socrates", 2], ["plato", 1]]

// Find concrete falsifying witnesses for universal invariants:
const everyoneIsTwo = forall([Person, [Nat, "n"]], (person, age) =>
  implies(Age(person, age), eq(age, two)),
);
counterexamples(everyoneIsTwo, model);
// {
//   holds: false,
//   checked: 2,
//   violations: [{ x: "plato", n: 1 }],
//   tuples: [["plato", 1]],
//   truncated: false,
//   exhausted: false,
//   steps: 20,
// }

// Give large predicates as tuple relations so queries join on the data:
const Knows = predicate("Knows", Person, Person);
const social = model.relation(Knows, [["socrates", "plato"]]);
const [a, b] = [v(Person, "a"), v(Person, "b")];
queryAssignments([a, b], Knows(a, b), social, { maxSteps: 10_000 });
// rows: [["socrates", "plato"]], exhausted: false

// Assemble a formal sorted Signature for static AST validation:
const sig = signature({ consts: [socrates, two], fns: [plus], preds: [Human, Mortal, Age] });

// Validate a formula loaded from storage (or produced by a model) before using it:
const decoded = decodeFormula(JSON.parse(JSON.stringify(rule)), sig, { requireClosed: true });
if (!decoded.ok) console.log(decoded.diagnostics); // each has code, symbol, message, and a path for shape errors
```

## Typed Building Blocks

| Construct | Builder API | Rendered ASCII / Unicode |
|---|---|---|
| Sorts | `const Person = sort<PersonId>("Person")` | sort `"Person"` |
| Variables | `const x = v(Person, "x")` | `x` (unique ID `v1`, `v2`, ...) |
| Constants | `const c = constant("socrates", Person)` | `socrates` (or quoted `"/path"`) |
| Functions | `const plus = fn("plus", [Nat, Nat], Nat)` | `plus(a, b)` |
| Predicates | `const Age = predicate("Age", Person, Nat)` | `Age(p, n)` (`predicate("p")` for 0-ary) |
| Connectives | `top`, `bottom`, `not`, `and`, `or`, `implies`, `iff` | `true`, `false`, `~` / `¬`, `&` / `∧`, `\|` / `∨`, `->` / `→`, `<->` / `↔` |
| Equality | `eq(a, b)`, `neq(a, b)` | `a = b`, `a != b` / `a ≠ b` (same-sort enforced) |
| Quantifiers | `forall(Person, (x) => ...)`, `exists([[Person, "p"], Nat], (p, y) => ...)` | `forall x. ...` / `∀x. ...`, `exists p y. ...` / `∃p y. ...` |
| Substitution | `substitute(formula, [subst(x, socrates)])` | capture-avoiding simultaneous replacement |
| Models | `defineModel().domain(...).const(...).fn(...).pred(...).relation(...)` | multi-sorted Tarski structure |

## Gotchas

- **Capture-free variable identity.** Every call to `v(...)`, `forall(...)`, or `exists(...)` allocates a fresh variable ID (`v1`, `v2`, ...). Nested quantifiers sharing the same label never shadow each other and print cleanly as `forall x x1. ...`.
- **Declare `.domain(sort, [...])` before `.const(sym, value)`.** `FiniteModel.const` validates immediately via `Object.is` that `value` belongs to `domain(sym.sort)`.
- **Herbrand constant fallback.** For string-valued domains, constants whose `name` appears in `domain(sym.sort)` resolve to `sym.name` automatically unless `defineModel({ herbrandConsts: false })` is set; non-string sorts (such as `Sort<number>`) require `.const(zero, 0)`.
- **Relations speed up top-level conjuncts only.** A relation atom drives the search when it is a top-level conjunct of the query (or of the premise in `counterexamples`). Under a quantifier, negation or disjunction it is still answered by a fast membership test, but its variables are not enumerated from the tuples.
- **`counterexamples(...).holds` can be `undefined`** when a budget is set and runs out before any violation is found. Check `exhausted`.
- **Same-primitive sorts.** If two distinct sorts share `string`, runtime checks still enforce `sort.name` equality on `fn`, `predicate`, `eq`, and `subst`; use string literal unions or branded types when compile-time distinction is also desired.

## API

See [API.md](./API.md) for complete type signatures.

## Development

```bash
npm run build        # tsc -> dist/
npm run typecheck    # tsc --noEmit
npm test             # vitest run
npx vitest run --typecheck.only --typecheck.include "src/**/*.test.ts"
```

## License

MIT © [QuokkaQuery](https://quokkaquery.com)

---

Part of the open-source tooling behind [QuokkaQuery](https://quokkaquery.com).
