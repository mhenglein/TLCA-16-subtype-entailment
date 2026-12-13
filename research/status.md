# Results and open questions

[TLCA 16](https://tlca.di.unito.it/opltlca/problem16.pdf) has a positive answer for one covariant binary constructor. The [Lean theorem](../lean/Subtail/TLCA16.lean) and [paper](../output/pdf/subtail-paper.pdf#page=28) cover arbitrary labelled trees, including infinite nonregular trees.

| Result | Scope |
|---|---|
| [C088](claims.md#c088) | Bottom, explicit top and product. At most four bottom/product decisions. |
| [C081](claims.md#c081) and [C085](claims.md#c085) | Bottom and product, with separate arbitrary-tree and finite-tree decisions. |
| [C084](claims.md#c084) | Lean checks supplied certificates. A separate [producer](../lean/README.md#produce-a-countermodel) constructs a graph and separating word for failed bottom/product queries. |
| [C086](claims.md#c086) | Terminal witness bound. The earlier concrete compiler estimate remains refuted. |
| [C087](claims.md#c087) | PSPACE hardness for arbitrary and regular bottom/product trees. The paper gives the reduction. |
| [C089](claims.md#c089), [C090](claims.md#c090) and [C091](claims.md#c091) | Fixed arity, graph preimages and an obstruction for function types. These have separate hypotheses. |

A resource limit leaves a computation unresolved.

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
| [70](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/70) | Determine the exact complexity and a separate lower bound for finite trees. |
| [72](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/72) | Extend the proof to competing constructors and other variances. |
| [73](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/73) | Check budget preservation in Lean for the direct terminal realization (C030). |
| [74](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/74) | Decide the function-only problem. One proposed additive encoding fails. |

[Publication and branch review](../notes/2026-12-13-publication.md) · [Experiment records](../experiments/README.md) · [Earlier work](archive.md)

## Active work and file ownership

Use [issue 37](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/37) and the relevant [open issues](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues) for current reservations. The [producer snapshot](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/68#issuecomment-7677187652) preserves the author's work and leaves the source reservation in place.

[Research tracker](README.md) · [Claim ledger](claims.md) · [Earlier state and failed approaches](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/7df2216127d065e952e6b639a4074608df78ba7c/STATE.md) · [Sources and credits](../paper/credits.md)
