# One interval in both directions of the Closure Lemma

The two proofs now use the same five tests for the ends and the steps of an
interval. The forward proof builds a run. The reverse proof reads a run and
checks that it returns to the old end for the first time.

## Follow one interval

Take two consecutive marks, `g` and `g + 1`. All observers active between
them must read the same physical steps. For a step at position `j`, they
share its emitted bit `b` and its two colours. They can change their own
controls differently.

1. **Build the run.** In [Coverage](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/f5e7ab0479ecc42b804604e70adbf53aeae3e1a3/lean/Subtail/RankQueryCoverage.lean#L2901),
   `Cov.xI` puts all active controls into one vector. `xI_allows` and
   `xI_step` check the colour and the move at each index. The move can be
   `S` or `K b`. The step also has to allow the next position. The lemmas
   `allowsNat_iff` and `moveNat_iff` connect natural-number codes to the
   observer's own states. [`zipAll_iff`](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/f5e7ab0479ecc42b804604e70adbf53aeae3e1a3/lean/Subtail/RankQuerySound.lean#L1343)
   requires equal vector lengths as well as agreement at every index.
   This rules out silently dropping a trailing control.
2. **Match both ends.** [`inode_initial` and `inode_final`](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/f5e7ab0479ecc42b804604e70adbf53aeae3e1a3/lean/Subtail/RankQueryCoverage.lean#L3157)
   supply the endpoint state, next bit, and control vector. On the left,
   `seen = 0` and the vector holds the initial controls. On the right,
   `seen = 1` and it holds the final controls. The proof uses
   [`interval_initial_iff` and `interval_final_iff`](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/f5e7ab0479ecc42b804604e70adbf53aeae3e1a3/lean/Subtail/RankQuerySound.lean#L742)
   from right to left, then uses `inode_run` in `interval_accepts`.
3. **Read the same run.** In [Sound](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/f5e7ab0479ecc42b804604e70adbf53aeae3e1a3/lean/Subtail/RankQuerySound.lean#L788),
   `interval_trace` uses the endpoint tests from left to right.
   `run_gen` recovers a physical path. `intervalStep_active` recovers
   each observer's move at its index, and `Recon.interval_run` puts the
   moves together.
4. **Check the first return.** An accepting endpoint alone does not
   exclude an earlier visit. [`gen_noHit`](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/f5e7ab0479ecc42b804604e70adbf53aeae3e1a3/lean/Subtail/RankQuerySound.lean#L214)
   excludes the old end at every strict prefix, including the empty one
   when the path is nonempty. `Recon.pre_noHit` transports that exclusion
   across the concatenation. `extRef_firstReturn` also needs a positive
   length and a hit at the final position.

[`closure_reverse`](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/f5e7ab0479ecc42b804604e70adbf53aeae3e1a3/lean/Subtail/RankQuerySound.lean#L2503) works with any enumeration of
diagrams. [`coverage` and `closure_iff`](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/f5e7ab0479ecc42b804604e70adbf53aeae3e1a3/lean/Subtail/RankQueryCoverage.lean#L4451) retain the
explicit finite diagram budget. These changes leave the separate weight
bounds, countermodel extraction and solver unchanged.

## Comparison

The only changes between [the baseline](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/a9f9aa7afe925f527055c14543fa1f7e2171df1f)
and [the proof revision](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/f5e7ab0479ecc42b804604e70adbf53aeae3e1a3) are in these two
modules. Counts include all five shared lemmas.

| Revision | Coverage lines | Sound lines | Total lines | Total bytes | Build (s) | Replay (s) | Combined (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Baseline | 4,527 | 2,494 | 7,021 | 319,202 | 85.09 | 64.13 | 154.48 |
| Shared tests | 4,493 | 2,513 | 7,006 | 319,013 | 63.54 | 55.92 | 127.09 |

For each run, start with a fresh checkout and no Lean build directory.
From `lean/`, use Lean 4.33.1 with `LEAN_NUM_THREADS=1`, run `lake build`,
then `lake env leanchecker Subtail`. Each column gives its own median
over three runs. The six runs alternated in pairs, shared first, baseline
first, then shared first. Combined times were 154.48, 159.73, 135.36 seconds
for the baseline and 114.95, 128.25, 127.09 seconds with shared tests.
Other work was running on this machine. The timings describe these runs
only. The main benefit is that each test now has one statement.

All 846 previous non-private, non-internal declarations in the two
modules kept their printed types and individual axiom dependencies.
The new inventory has 857 entries, including six generated entries.
The Lean examples, the first-return checks, the shared-interval and
multi-atom cases, the rank-query and compiler comparisons, and the
dependent decision audits passed. The quick fixture run has a work cap.
The kernel replay checks the general theorem independently of the finite
examples.
