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

## Replay an older check

From a full clone, extract the snapshot into a fresh directory. Run the command in its experiment record there. For checks that inspect Git history, use a full clone at the linked revision instead.

```sh
snapshot=a5c437e80e41108f77f3498bc3599bc877476d4f
dest=$(mktemp -d)
git archive "$snapshot" | tar -x -C "$dest"
(cd "$dest" && python3 experiments/run_experiments.py)
```

Use `git show "$snapshot:notes/proof-audit.md"` to read one file. The [history of contributions](../paper/credits.md) identifies the earlier source revisions. A historical result applies to its recorded inputs and assumptions.
