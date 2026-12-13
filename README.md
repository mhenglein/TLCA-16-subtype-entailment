# September 2026 research archive

Each link opens an original snapshot of the TLCA 16 project. The sixteen snapshots
preserve 81 commits outside the [current proof](https://github.com/mhenglein/TLCA-16-subtype-entailment).
Some contain incomplete arguments or superseded checks. The
[research record](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/main/research/archive.md)
distinguishes those attempts from the results in use.

## Original snapshots

| Former tag | Commit |
|---|---|
| `archive/integration/consolidate-open-research-2026-09-08` | [`8fab0ca45653`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/8fab0ca45653bc3191d9d80104603ab0d8e6d906) |
| `archive/integration/heldback-12-14-2026-09-08` | [`c4b277e6a14d`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/c4b277e6a14dc6ccd4fd04e7db21fafdcaed326f) |
| `archive/integration/repair-12-14-current-main` | [`684e7bca4bac`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/684e7bca4bacad547dbf21ac608c018dddc6677c) |
| `archive/maintenance/strategy-refresh-20260909` | [`76535d8a45f1`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/76535d8a45f138dfc60c438876fcc0a041acb6f0) |
| `archive/research/a017-regular-family-complexity` | [`d30e52e58ca5`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/d30e52e58ca5fa9c94d06a8e86288be038c49590) |
| `archive/research/delimited-convolution-and-nonconvergence` | [`df54d87ec443`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/df54d87ec4432f489d0b845c7834612f6af70c12) |
| `archive/research/modular-sync-refutes-q002-q003` | [`256b28776763`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/256b28776763457cce9574a0bad8fea1d0b258ed) |
| `archive/research/no-certificate-five-state` | [`65170db707b0`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/65170db707b03e3b4e94ff3d04eb9eb1c6c10324) |
| `archive/research/run-normalization-and-target-local-pumping` | [`76ec78fee3e4`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/76ec78fee3e49fa22530f5272c57a366106c8d7c) |
| `archive/research/run-profile-normalization` | [`fbce4a9825c6`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/fbce4a9825c60169db94f204c706436011345a5d) |
| `archive/research/source-capture-20260909-checks` | [`b80c85681a8e`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/b80c85681a8e8b00f14ba9ee5ef8bbbe2136b8b4) |
| `archive/research/source-capture-20260909-verified` | [`4732f2ac573f`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/4732f2ac573f9a1c3e66904f35090e0085e4e86c) |
| `archive/research/target-free-prefix-saturation` | [`6a13dfb3bf90`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/6a13dfb3bf90da83deefe3cf5749cbf6949fa052) |
| `archive/research/terminal-copy-synchronization` | [`e65ce9a6e029`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/e65ce9a6e029842a7c5a021fa4e9cf9f8bd1c94a) |
| `archive/research/terminal-run-normalization` | [`5687b3eb4cda`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/5687b3eb4cdab919e7c259d9e9882bca9015c061) |
| `archive/research/whole-word-sync-and-skeleton-lower-bound` | [`c73f5af1240a`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/c73f5af1240ae7b1f019cf9df3130791c93b8422) |

## Retrieve a snapshot

[tags.tsv](tags.tsv) lists the former lightweight tag names and their full
commit IDs, separated by a tab. Each commit is a direct parent of this index.
The original commits, files and parent relationships are unchanged.

From a clone, use the ID in the second column to inspect a snapshot. For
example, these commands print the index and inspect the first snapshot.

```sh
git fetch origin tag archive/september-2026
git show archive/september-2026:tags.tsv
git show --stat 8fab0ca45653bc3191d9d80104603ab0d8e6d906
```

The two separately cited archives remain available at
[regular-middle-erasure](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/archive/research/regular-middle-erasure)
and [repair-pr12-pr14](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/archive/integration/repair-pr12-pr14).
