# Results and open questions

[TLCA 16](https://tlca.di.unito.it/opltlca/problem16.pdf) has a positive answer for one covariant binary constructor. The [Lean theorem](lean/Subtail/TLCA16.lean) and [paper](paper/manuscript.md#14-adding-an-explicit-top-element) cover arbitrary labelled trees, including infinite nonregular trees.

| Result | Scope |
|---|---|
| [C088](research/claims.md#c088) | Bottom, explicit top and product. At most four bottom/product decisions. |
| [C081](research/claims.md#c081) and [C085](research/claims.md#c085) | Bottom and product, with separate arbitrary-tree and finite-tree decisions. |
| [C084](research/claims.md#c084) | Lean checks supplied finite-graph countermodels. The extractor and JSON parser are separate. |
| [C086](research/claims.md#c086) | Terminal witness bound. The earlier concrete compiler estimate remains refuted. |
| [C087](research/claims.md#c087) | PSPACE hardness for arbitrary and regular bottom/product trees. The paper gives the reduction. |
| [C089](research/claims.md#c089), [C090](research/claims.md#c090) and [C091](research/claims.md#c091) | Fixed arity, graph preimages and an obstruction for function types. These have separate hypotheses. |

The exact complexity, function-only decision and competing constructors remain open here. A resource limit leaves a computation unresolved. The [experiment records](experiments/README.md) preserve the inputs and limits.

## Active work and file ownership

Use [issue 37](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/37) and the relevant [open issues](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues) for current reservations. The [countermodel producer](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/68) remains separate.

[Research tracker](research/README.md) · [Claim ledger](research/claims.md) · [Earlier state and failed approaches](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/7df2216127d065e952e6b639a4074608df78ba7c/STATE.md) · [Sources and credits](HISTORY.md)
