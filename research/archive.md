# Earlier work

Use the [current results](status.md) and [claim ledger](claims.md) for the status of a theorem. The [full snapshot before the cleanup](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/a5c437e80e41108f77f3498bc3599bc877476d4f) preserves the earlier directory layout, original commands and data together. Its commit is an ancestor of the current proof.

| If you need | Start here |
|---|---|
| Why an approach failed | [Attempt histories](approaches/) and [counterexamples](conjectures/) |
| Early proof drafts or the original audit | [Dated notes](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/a5c437e80e41108f77f3498bc3599bc877476d4f/notes), [September review](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/REVIEW.md), [literature search](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/a5c437e80e41108f77f3498bc3599bc877476d4f/notes/prior-work) |
| Old plans and alternative arguments | [September programme](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/research/PLAN.md), [earlier outlines](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/a5c437e80e41108f77f3498bc3599bc877476d4f/research) |
| Intermediate fixed-point variants | [Dominance](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/notes/2026-12-13-antichain.md), [sparse tables](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/notes/2026-12-13-sparse.md), [nested restarts](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/notes/2026-12-13-nested.md), [recovery](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/notes/2026-12-13-recovery.md), [trimming](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/notes/2026-12-13-trim.md) |
| Scripts or measurements from an earlier run | [Experiment index](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/experiments/README.md), [code](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/a5c437e80e41108f77f3498bc3599bc877476d4f/experiments), [outputs](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/a5c437e80e41108f77f3498bc3599bc877476d4f/results) |
| September publication checks | [Reproduction record](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/results/publication-reproduction-20260921.json), [complete logs](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/a5c437e80e41108f77f3498bc3599bc877476d4f/results/publication-run-20260921) |
| The previous paper | [PDF](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/output/pdf/subtail-paper.pdf), [source](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/output/pdf/subtail-paper.tex), [declaration map](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/paper/lean-map.md) |

## Branches consolidated on 13 December 2026

All 27 branch tips reviewed after [the cleanup](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/525cec4dfcd4f961c72d971ede49b670b053ed21)
are ancestors of [the combined revision](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/65b9a899d99556783e8809e54ff8b017a360751f).
The [earlier inventory](../results/2026-12-13-branch-review.tsv) gives the original names and commits for the 26 September tips.
The [equality proof](../notes/2026-12-13-equality.md) already belonged to the cleanup snapshot.

| September work | Where to find it |
|---|---|
| Graph producer | [Proof and checks](../lean/README.md#produce-a-countermodel). The six source and evidence files match [the reviewed contribution](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/049aa110cf13688d4058b1cbecf80aa0fc3a7fb6). The shared Lean workflow replaces its branch-only job. |
| Twelve matching contributions | The [infinite-path proofs](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/44a64701046cd70975212fada85f71b95385707c), [witness, certificate and finite-tree proofs](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/77da03b6200f2d7875a06e802644306d920f225a) and [stack and solver checks](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/e77a0a101528e494e27fa259a08eb83c2abb1a40) already matched the current files byte for byte. |
| Earlier cost analyses, tests and reviews | The [original notes](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/a5c437e80e41108f77f3498bc3599bc877476d4f/notes) preserve the arguments. The corrected solver and validation programs remain in use. The [finishing and weight proofs](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/75cbddeeabcb6f4fd3e3145dca157644cf12aa10) use the shared workflow. |
| Five alternative proofs | The [mathematical review](../notes/2026-12-13-publication.md#lessons-from-the-other-branches) records the useful trace, mark and transport lemmas. Use [soundness](../lean/Subtail/RankQuerySound.lean) and [coverage](../lean/Subtail/RankQueryCoverage.lean) for the checked argument. The alternate generator failed to compile. A [counterexample](../experiments/finish_step_counterexample.lean) refutes the draft finishing step. |

The earlier proofs and failed attempts remain available by commit. To see how
each contribution was handled, run `git log --first-parent 525cec4..65b9a89`.

## Replay an older check

From a full clone, extract the snapshot into a fresh directory. Run the command in its experiment record there. For checks that inspect Git history, use a full clone at the linked revision instead.

```sh
snapshot=a5c437e80e41108f77f3498bc3599bc877476d4f
dest=$(mktemp -d)
git archive "$snapshot" | tar -x -C "$dest"
(cd "$dest" && python3 experiments/run_experiments.py)
```

Use `git show "$snapshot:notes/proof-audit.md"` to read one file. The [history of contributions](../paper/credits.md) identifies the earlier source revisions. A historical result applies to its recorded inputs and assumptions.
