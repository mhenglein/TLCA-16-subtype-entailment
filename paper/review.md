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

The [comparison of all 30 numbered statements](../notes/2026-12-15-paper-correspondence.md#correspondence-review) follows Andy Gordon’s review. The [default library](../lean/Subtail.lean) now includes the terminal bound and the regular model producer. The [declaration map](lean-map.md) identifies the two external inputs to the checked class transfers in Section 12.

The new theorem uses `PaperTrees.Entails`. The checked inverses `prune_totalize` and `totalize_prune` give a bijection with the earlier total labellings. `below_iff` transports the independent root order. Evaluation and satisfaction commute with the conversion. `four_calls` proves equality with the executable test for the two inconsistency questions and both comparisons. The noncomputable conversion appears only in proofs. The test runs on finite syntax.

### Space bounds in Section 12

The [proof revision](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/8f844ce302f7317fb572bf7e7bf063383e4327d4) checks the [two reductions and their costs](../notes/2026-12-15-section12.md). `proposition_12_1` assumes `PSpace np99` and decides the language of constant-free inputs over arbitrary bottom/product trees. The target order compares labels only on common addresses. `theorem_12_3` and `theorem_12_3_full` assume `Hard hr98` and establish hardness for the shallow satisfiable systems and the full languages, respectively. Both cover arbitrary and regular valuations. No finite-tree transfer follows.

The local Lean 4.33.1 build passed. The bundled kernel checker replayed each of the 84 default modules. [PaperAudit](../lean/PaperAudit.lean) checked 1,605 declarations across 20 modules and excluded choice from 23 executable definitions. The three complexity declarations use only `propext`, `Quot.sound` and `Classical.choice`. The evidence of regular satisfiability in `Lower.translate` uses choice. `Lower.feed_input` identifies its word with the output of the executable filter, which does not use choice.

An independent automated reader compared the [revised manuscript](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/e4042569b70bf6cb10fc5a01c323ace1122549e6/output/pdf/subtail-paper.tex) with the new Lean definitions, the automata semantics and all three Section 12 map entries. The reader checked both tree domains, the external hypotheses, rejection of malformed inputs, the two output bounds and the logarithmic cap. The review found no discrepancy. It compared the given arguments and did not independently prove the cited results.

The revised paper retains all 30 numbered statements, 107 labels, 25 citation commands and the bibliography. The standalone ZIP reproduced the 36-page PDF byte for byte. All pages were inspected. The [integration record](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/83) gives the revisions and test results.

### Partial-tree checks on 15 December

Separate automated readings compared the tree definitions and both directions of the reductions with the manuscript. One reader questioned the final letter in the proof of Theorem 12.3. A run reading just the prefix can stop at a state with no outgoing edge. Universality supplies a run on the prefix **followed by zero**. The prefix of that run gives the required state with an outgoing edge, exactly as in [`excludes`](../lean/Subtail/PaperAutomata.lean#L104). The revised proof makes the split explicit.

The local Lean 4.33.1 build at [44cb48b](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/44cb48b70bb9668da80fba28cb64963de99d6a6c) passed. The bundled kernel checker replayed each of the 71 default modules. [PaperAudit](../lean/PaperAudit.lean) checked 505 declarations across seven modules and excluded classical choice for ten executable definitions. Both the partial-tree decision theorem and the four-query proof use `propext`, `Quot.sound` and `Classical.choice`. The executable decision uses only the first two.

The [revised source](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/30a19e5d6a00be6d3af8796a467fc594dc6a58a8/output/pdf/subtail-paper.tex) preserves all 30 numbered result statements, labels, citations and bibliography. Rebuilding the standalone source with Tectonic 0.17.0 reproduced the distributed PDF byte for byte. See [issue 82](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/82) for integration and test evidence.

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
