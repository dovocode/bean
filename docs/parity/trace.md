# Follow one proof from a claim to a verdict

Start with `either_route` in [Propositional Logic](../../examples/propositional.bean). A customer offers a card or cash. Each payment method counts as paid. Can the shop mark the order paid if only the card rule is available?

Try it from the repository root.

```sh
cargo build --offline --locked
target/debug/bean verdict examples/propositional.bean --show-proof
target/debug/bean emit bean examples/propositional.bean > target/routes.bean
target/debug/bean replay examples/propositional.bean target/routes.bean
sed '/given by_cash:/d' examples/propositional.bean > target/no-cash.bean
target/debug/bean verdict target/no-cash.bean
```

The first run checks 11 laws. The saved script splits the offer into two cases and uses the matching rule in each one. The final command fails at `either_route`. Cash is still possible. Restore `given by_cash: cash implies paid` to repair the missing case. The [automated tests](../../tests/propositional.rs) also change a saved step and the original claim independently. Replay must reject each change.

## What must be correct

| Stage | What can affect acceptance |
| --- | --- |
| [Read the file](../../src/main.rs) | The CLI chooses the theory path. Import resolution and source locations determine which declarations Bean sees. |
| [Expand the script](../../src/certify/tactics.rs) | Expansion must preserve the law, scope, step order and indentation. It also replaces successful searches with ordinary steps on export. |
| [Load declarations](../../src/certify/native/declarations.rs) | The checker parses binders and propositions, checks types and introduces earlier declarations into scope. A mistaken type or assumption here changes the question. |
| [Propose steps](../../src/certify/native/proof/tautology.rs) | Search can fail or run out of budget. Its success alone cannot close a goal. It must supply a script. |
| [Check the steps](../../src/certify/native/proof/search.rs) | `Checker::replay` sends the original goal and proposed script to [the ordinary proof checker](../../src/certify/native/proof.rs). Case splitting must require both branches. A local fact may close only a matching goal. A successful script must leave no open goals. The type checker, substitution and conversion rules are trusted here. |
| [Report or replay](../../src/certify/mod.rs) | `verify` reports a verdict after checking the declarations. `portable` compares the saved statements to the original and checks the explicit steps. Both use the same native checker. |

This example uses no foreign proof helper. The Lean and Rocq comparisons also rely on the translation preserving each claim. They check the exported text in separate tools. The program proof kernel, symbolic model checker and generated runtime code use different paths and need their own reviews.
