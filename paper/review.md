# TLCA 16 theorem review

[Checked proof revision](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/a3c4cf7fbab9cd8fb36ad0ede6923d628e07aad1) · [Manuscript revision](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/8ef571f3957df62366cd53282f838b997ac9b00c) · [Original problem](https://tlca.di.unito.it/opltlca/problem16.pdf)

## Statement comparison

Rehof asks whether a finite conjunction of inequalities implies another inequality for every assignment. The [exported theorem](../lean/Subtail/TLCA16.lean) has this form.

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
| Infinite trees | `Tree.label` accepts every finite address. Leaf labels persist on extensions. Pruning below leaves recovers the usual domain. No regularity assumption appears. |
| Validity | `Entails` universally quantifies valuations. Inconsistent premises imply every query. |

The binary constructor is covariant in both arguments, as in the product interpretation of the problem. Finite expressions do not restrict the size of the trees assigned to variables.

## Independent checks

Separate automated reviewers examined the mathematical argument and the Lean definitions. These were targeted reviews, not external peer review.

- The paper-first review checked the full-tree question, the role of compatibility in Section 14 and the direct projection. The expression carrier is used only in the proof. The program translates the finite input, shifts each variable and reserves slot zero.
- The first Lean review identified a missing connection between pairs of predicates and labelled trees. The second inspection confirmed the repair. `below_iff` relates the root rule to pointwise order. `realize` constructs a labelled tree from any covering pair. `eval_below` and `entails_iff` transport evaluation and universal validity. Section 14.1 gives the separate pruning argument for partial domains.
- The reviews distinguished the [finite-tree result](../lean/Subtail/FiniteTreeDecision.lean) from the explicit-top result and checked that neither the fallback nor the consistency tests require a bound from the caller.

## Simplification and controls

[Baseline](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/7df2216127d065e952e6b639a4074608df78ba7c) and final builds used Lean 4.33.1. The reference and gated solvers now share the shortcut logic. One induction gives both bounds on raw marks. The dual lifting proofs use the same projection argument in both directions.

The four edited proof modules lost 117 lines in total. The two new modules add 392 lines for the compiler and labelled-tree proof. The original arbitrary-tree theorem still imports 41 project modules. Traversing its type and proof dependencies, including generated declarations rooted at `Subtail`, counted 2,936 before and 2,931 after. The new labelled-tree endpoint reaches 48 modules.

The lower bound on the fresh variable alone forces the full product tree. With only that inequality, the mirrored root-clash test exceeded a 20-second cap. The compiler also emits the converse, which lets the solver use it as a premise. All [ten controls](../lean/Examples16.lean) then completed. The extra product occurrence can increase the size of other inputs.

Two cold builds of the same two targets, `Subtail.EntailmentDecision` and `Subtail.ExplicitTopDualProjection`, took 77.05 seconds before and 91.74 seconds after. The second overlapped other checks. These single observations establish no speedup. No tight complexity bound follows.

The three Boolean definitions depend on `propext` and `Quot.sound`. Their correctness proofs also use `Classical.choice`. [Reproduction commands](../lean/README.md) · [Declaration map](lean-map.md)
