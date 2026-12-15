# Results and open questions

[TLCA 16](https://tlca.di.unito.it/opltlca/problem16.pdf) has a positive answer for one covariant binary constructor. The [Lean theorem](../lean/Subtail/PaperTrees.lean#L382) and [paper](../output/pdf/subtail-paper.pdf#page=29) cover arbitrary partial trees, including infinite nonregular trees.

| Result | Scope |
|---|---|
| [C088](claims.md#c088) | Bottom, explicit top and product. Lean checks the [partial-tree correspondence](../notes/2026-12-15-paper-correspondence.md) and four top-free queries. |
| [C081](claims.md#c081) and [C085](claims.md#c085) | Bottom and product, with arbitrary and finite entailment decisions and a normalized finite satisfiability test. |
| [C084](claims.md#c084) | Lean checks supplied certificates and proves regular and arbitrary entailment equivalent. A [producer](../lean/README.md#produce-a-countermodel) constructs a graph and separating word for failed bottom/product queries. |
| [C030](claims.md#c030) | For terminal accepting states, Lean checks the direct realization, both budget tests and least successful totals. [Simultaneous starts](../notes/2026-12-15-c030-budgets.md#a-set-of-starts) require all ordered pairs. |
| [C086](claims.md#c086) | Terminal witness bound. The earlier concrete compiler estimate remains refuted. |
| [C087](claims.md#c087) and [C088](claims.md#c088) | [Section 12 in Lean](../notes/2026-12-15-section12.md) checks the constant-free PSPACE upper bound from restricted entailment and logspace hardness for arbitrary and regular trees from CLOSED-UNIV. Each implication has one external premise. |
| [C092](claims.md#c092) and [C094](claims.md#c094) | [Entailment is coNEXPTIME-complete](../notes/2026-12-14-space-70.md) over arbitrary and regular trees with or without top. Existence of an infinitely extendable witness is PSPACE-complete. The terminal branch is NEXPTIME-complete. |
| [C093](claims.md#c093) | [Finite bottom/product entailment is coNP-complete](../notes/2026-12-14-finite-70.md). With explicit top the finite case is coNEXPTIME-complete. |
| [C089](claims.md#c089), [C090](claims.md#c090) and [C091](claims.md#c091) | Fixed arity, graph preimages and an obstruction for function types. These have separate hypotheses. |

The classifications in C092–C094 use polynomial-time many-one reductions on the full input. These are written proofs with independent review. [Henglein et al.](https://github.com/noti0na1/deci-nsse/blob/fa68a6be8b8e5133f65f0a4d191099907ef26459/paper/sections/complexity.tex#L4-L33) give the explicit-top theorems. The [optional Lean module](../lean/Subtail/Complexity70.lean) checks the terminal border bound, stopping-table reduction, finite short description and unary reduction. A resource limit leaves a computation unresolved.

## Fixed-point solver

The [fixed-point proof](../notes/2026-12-13-fixed-point.md) gives an alternative decision for terminal paths. [Live deletion](../notes/2026-12-13-live.md) permits replacing a stop even on a legal path. [Interval checks](../notes/2026-12-13-overlap.md) handle overlapping ranges, but can miss a comparison on a partial order.

The [complete test](../notes/2026-12-13-poset.md) keeps one representative per maximal class. A single legal extension covers every future input. Lean proves the decision agrees at every finite depth for safe references. This optional solver leaves the public entailment theorem unchanged.

The [equality proof](../notes/2026-12-13-equality.md) shows why point queries alone can require a full scan even on a chain. The finishing rule admits a complete test using at most one more probe than the number of states. Measurements include gains and regressions. It remains open here whether a path-specific test can safely discard more classes.

## Remaining work

| Issue | Question or decision |
|---|---|
| [65](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/65) | Author and affiliation metadata, licensing and a tagged release remain owner decisions. |
| [66](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/66) | Can the raw six-variable case finish under the same 20-second limit? |
| [67](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/67) | Exercise successful depth-two terminal promotion automatically and through full expressions. A synthetic promotion test alone is insufficient. |
| [68](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/68) | Construct the remaining certificate data and verify the Python extractor, finite-tree case and JSON boundary. |
| [70](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/70) | Can the $2^{O(n^4)}$ terminal address bound be reduced to $2^{O(n)}$ in normalized controls, matching [the counter family](../notes/2026-12-14-space-70.md#exponentially-long-unique-separator)? |
| [72](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/72) | Handle multiple constructor labels. Separately, is entailment decidable with bottom and one function constructor? C091 rules out one additive encoding. The [external signed theorem](https://github.com/noti0na1/deci-nsse/blob/fa68a6be8b8e5133f65f0a4d191099907ef26459/paper/sections/app-general.tex#L11-L42) includes top. |

[Publication and branch review](../notes/2026-12-13-publication.md) · [Experiment records](../experiments/README.md) · [Earlier work](archive.md)

## Active work and file ownership

Follow the [coordination guide](../.github/CONTRIBUTING.md#coordinate-shared-work) in the issue that owns the task. The [countermodel producer handoff](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/68#issuecomment-7677187652) leaves the author's source reservation in place.

[Research tracker](README.md) · [Claim ledger](claims.md) · [Earlier state and failed approaches](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/7df2216127d065e952e6b639a4074608df78ba7c/STATE.md) · [Sources and credits](../paper/credits.md)
