# TLCA 16 theorem review

[Partial-tree proof](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/44cb48b70bb9668da80fba28cb64963de99d6a6c) · [Earlier labelled-tree proof](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/a3c4cf7fbab9cd8fb36ad0ede6923d628e07aad1) · [Earlier manuscript](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/8ef571f3957df62366cd53282f838b997ac9b00c) · [Original problem](https://tlca.di.unito.it/opltlca/problem16.pdf)

## Statement comparison

Rehof asks whether a finite conjunction of inequalities implies another inequality for every assignment. The [exported theorem](../lean/Subtail/PaperTrees.lean#L382) has this form.

```lean
theorem entailsCheck_correct (G : Input n) (s t : Expr n) :
    ExplicitTopDecision.entailsCheck G s t = true ↔ Entails G s t
```

| Original concept | Lean interpretation |
|---|---|
| Variables in the constraints or query | Index the finitely many names by `Fin n`. A valuation assigns one tree to each index. |
| Finite terms | `Expr n` has variables, bottom, top and a binary product. |
| Finite conjunction | `Input n` lists pairs of terms. The premise holds for every list member, so duplicates have no effect. |
| Nonstructural order | `RootRule` permits bottom on the left, top on the right or products ordered in both children. `Below` takes the greatest such relation. |
| Infinite trees | `Tree.node` assigns one label to each actual node. The root exists and each child exists exactly for products. There is no depth, regularity or computability assumption. |
| Validity | `Entails` universally quantifies valuations. Inconsistent premises imply every query. |

The binary constructor is covariant in both arguments, as in the product interpretation of the problem. Finite expressions do not restrict the size of the trees assigned to variables.

## Correspondence with the manuscript

The [comparison of all 30 numbered statements](../notes/2026-12-15-paper-correspondence.md#correspondence-review) follows Andy Gordon’s review. The [default library](../lean/Subtail.lean) now includes the terminal bound and the regular model producer. The [declaration map](lean-map.md) distinguishes the semantic proofs from the complexity arguments in Section 12.

The new theorem uses `PaperTrees.Entails`. The checked inverses `prune_totalize` and `totalize_prune` give a bijection with the earlier total labellings. `below_iff` transports the independent root order. Evaluation and satisfaction commute with the conversion. `four_calls` proves equality with the executable test for the two inconsistency questions and both comparisons. The noncomputable conversion appears only in proofs. The test runs on finite syntax.

## Earlier independent checks

Separate automated reviewers examined the mathematical argument and the Lean definitions. These were targeted reviews, not external peer review.

- The paper-first review checked the full-tree question, the role of compatibility in Section 14 and the direct projection. The expression carrier is used only in the proof. The program translates the finite input, shifts each variable and reserves slot zero.
- The first Lean review identified a missing connection between pairs of predicates and labelled trees. The second inspection confirmed the repair. `below_iff` relates the root rule to pointwise order. `realize` constructs a labelled tree from any covering pair. `eval_below` and `entails_iff` transport evaluation and universal validity. Section 14.1 gives the separate pruning argument for partial domains.
- The reviews distinguished the [finite-tree result](../lean/Subtail/FiniteTreeDecision.lean) from the explicit-top result and checked that neither the fallback nor the consistency tests require a bound from the caller.

## Earlier simplification and controls

[Baseline](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/7df2216127d065e952e6b639a4074608df78ba7c) and final builds used Lean 4.33.1. The reference and gated solvers now share the shortcut logic. One induction gives both bounds on raw marks. The dual lifting proofs use the same projection argument in both directions.

The four edited proof modules lost 117 lines in total. The two new modules add 392 lines for the compiler and labelled-tree proof. The original arbitrary-tree theorem still imports 41 project modules. Traversing its type and proof dependencies, including generated declarations rooted at `Subtail`, counted 2,936 before and 2,931 after. The new labelled-tree endpoint reaches 48 modules.

The lower bound on the fresh variable alone forces the full product tree. With only that inequality, the mirrored root-clash test exceeded a 20-second cap. The compiler also emits the converse, which lets the solver use it as a premise. All [ten controls](../lean/Examples16.lean) then completed. The extra product occurrence can increase the size of other inputs.

Two cold builds of the same two targets, `Subtail.EntailmentDecision` and `Subtail.ExplicitTopDualProjection`, took 77.05 seconds before and 91.74 seconds after. The second overlapped other checks. These single observations establish no speedup. No tight complexity bound follows.

The three Boolean definitions depend on `propext` and `Quot.sound`. Their correctness proofs also use `Classical.choice`. [Reproduction commands](../lean/README.md) · [Declaration map](lean-map.md)
