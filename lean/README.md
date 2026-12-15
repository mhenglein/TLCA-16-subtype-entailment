# Verify subtype entailment

The [toolchain](lean-toolchain) pins Lean 4.33.1. There are no third-party Lean packages. Run these commands from the repository root.

```sh
cd lean
lake build
lake env leanchecker Subtail
lake env lean PaperAudit.lean
lake env lean Examples16.lean
lake env lean --run ../paper/example.lean
```

The ten checks in [Examples16](Examples16.lean) fail if a Boolean answer changes. The [paper example](../paper/example.lean) prints `true`, `false`, `false`, `true`. The last two answers differ because the premise `x × ⊥ ≤ x` forces an infinite left branch. It has no finite model.

## Read the theorem

[PaperTrees](Subtail/PaperTrees.lean) defines the actual nodes of each tree independently of the solver. Every tree has a root. Only products have children, always two. Bottom and top are leaves. A relation respects the root rule if each related pair starts with bottom on the left, top on the right, or two products with related children. `Below` takes the union of all such relations.

```lean
theorem entailsCheck_correct (G : Input n) (s t : Expr n) :
    ExplicitTopDecision.entailsCheck G s t = true ↔ Entails G s t
```

1. Totalization repeats a leaf label on every extension. Pruning and totalization are inverse and preserve and reflect subtyping. [Total labelled trees](Subtail/TLCA16.lean) correspond to two prefix-closed sets covering all addresses. One records non-bottom labels and the other non-top labels.
2. [Projection](Subtail/ExplicitTopDecision.lean) translates finite syntax twice. [Lifting](Subtail/ExplicitTopDualProjection.lean) shows why a countermodel for one projection suffices when both projections have models.
3. [Bottom/product entailment](Subtail/EntailmentDecision.lean) combines [normalization](Subtail/ExpressionNormalization.lean), [separation](Subtail/SubtypeTerminalBridge.lean), [terminal witnesses](Subtail/RankQueryDecision.lean) and [infinite continuations](Subtail/InfiniteDecision.lean). The [faster entry point](Subtail/EntailmentFast.lean) proves equality to the reference Boolean.
4. [Finite-tree entailment](Subtail/FiniteTreeDecision.lean) uses a separate growth test for the bottom/product signature.

## Audit dependencies

From the repository root, after the build, run

```sh
(cd lean && lake build +Subtail.ExpressionNormalizationAudit)
python3 scripts/check_entailment_decision.py
python3 scripts/check_explicit_top.py
python3 scripts/check_finite_tree_decision.py
```

[PaperAudit](PaperAudit.lean) also checks the default imports, leaf and infinite-tree examples, 20 modules and 23 executable definitions. [PaperModels](Subtail/PaperModels.lean) proves the regular and finite transfers. [PaperPaths](Subtail/PaperPaths.lean) checks labelled first returns and safe prefixes. [PaperGuards](Subtail/PaperGuards.lean) and [PaperAutomata](Subtail/PaperAutomata.lean) check the semantic reductions in Section 12.

[Section 12](Subtail/Section12.lean) proves the polynomial-space upper bound from `PSpace np99` and both logspace hardness transfers from `Hard hr98`. [The machine model](Subtail/Section12Machine.lean) charges stored symbols and delimiters. The [guard compiler](Subtail/Section12Upper.lean) and [three-state filter](Subtail/Section12Hardness.lean) have checked space and output bounds. The two [literature results](../notes/2026-12-15-section12.md) are explicit hypotheses. The identification with textbook machine conventions is an ordinary argument.

These decision audits check transitive axiom dependencies. Proofs may use `propext`, `Quot.sound` and `Classical.choice`. The audited decision functions exclude choice. [Paper correspondence](../paper/lean-map.md) · [Independent review](../paper/review.md)

## Verify terminal budget preservation

For binary automata whose accepting states have no outgoing transitions,
the [direct realization](Subtail/TerminalRealizationModel.lean) preserves
witness words. The optional [budget proof](Subtail/TerminalBudgetPilot.lean)
preserves both tests at each word and budget, and the least successful total
when one exists. For [several starts](Subtail/TerminalBudgetStarts.lean),
requiring one common address in one model needs all ordered pairs of starts.

From the repository root, run the clean kernel replay and the separate
bounded Python comparison with Python 3.11 or newer.

```sh
python3 -I supplements/replay.py
python3 -IB supplements/check_budgets.py
```

See the [argument, counterexample and audit](../notes/2026-12-15-c030-budgets.md).
These optional modules leave the default decision proof unchanged.

## Produce a countermodel

For bottom and product, the [producer](Subtail/RegularCountermodelProducer.lean)
returns `none` exactly when the query follows. Otherwise it returns a finite
graph, variable roots and a separating word. A cycle can represent an infinite
tree. The [certificate checker](Subtail/RegularTreeCertificate.lean) also
requires an expression map and a simulation relation.

Run the [producer checks](../scripts/check_regular_producer_68.py) from the repository root.

```sh
python3 scripts/check_regular_producer_68.py --lean --lean-timeout 900 --output tmp/producer.json
```

Check that Python and all six Lean stages report `PASS`. A timeout leaves the result
unknown. Some producer definitions depend on `Classical.choice` through proofs.
The [proof and audit](../notes/2026-09-20-regular-producer-68.md) explain the
limits of the generated code review and the separate Python implementation.

## Optional fixed-point solver

[Equality shortcuts](../notes/2026-12-13-equality.md#reproduce) can skip inputs when the rule supplies enough information. [Equal.check_correct](Subtail/FPEqualEval.lean) transfers correctness from the complete solver below. [The lower bound](Subtail/FPEqualLower.lean) shows why equal black-box responses can still require every point.

[Exact local dominance](Subtail/FPPosetGroups.lean) works on any finite
input preorder with a decidable comparison and a covering list. The
[solver](Subtail/FPPosetEval.lean) still starts from bottom. It keeps
one stop per maximal class and proves agreement with the earlier
[interval solver](Subtail/FPOverlapEval.lean) for every safe reference
and finite depth. These modules are separate from the default library.
From the repository root, run

```sh
cd lean
lake build +Subtail.FPPosetEval +Subtail.FPPosetArms +Subtail.FPOverlapChain +Subtail.FPLiveSize
lake env leanchecker Subtail.FPPosetEval
lake env lean ../experiments/fp_poset_compare.lean
lake env lean ../experiments/fp_poset_witness.lean
```

[Ordinary proof, examples and measurements](../notes/2026-12-13-poset.md)
