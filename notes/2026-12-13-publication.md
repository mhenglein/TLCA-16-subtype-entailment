# TLCA 16 publication and branch review

13 December 2026 · [Coordination and final GitHub readback](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/37)

Public main started at `1494143`. The [inventory](../results/2026-12-13-branch-review.tsv)
records all 66 remote heads at the first inspection. No pull request was open.
The last column names the issue and comment for each handoff. The current
research branch advanced from the [ordinary proof](2026-12-13-poset.md)
at `fcb30e1` through `c4db328` before the publication changes.

## Integrated results

The [paper](../output/pdf/subtail-paper.pdf) and [editable LaTeX](../output/pdf/subtail-paper.tex)
keep their published paths. The TeX includes its bibliography and formatting.
The [build](../paper/README.md#reproduce-the-paper) uses Tectonic directly.
The [previous Markdown](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/14941434c77240482d65734970e1fdc144bc29be/paper/manuscript.md)
remains pinned for the older reviews. The new PDF has the same extracted
text on all 34 pages. A fresh build of the lone TeX file at
`6835683` reproduced the PDF at `ed93ef6` byte for byte. The [original statement comparison](../paper/review.md)
and [declaration map](../paper/lean-map.md) still apply.

The optional terminal solver progresses from [live substitution](2026-12-13-live.md)
at `a231fc6`, through [interval comparison](2026-12-13-overlap.md) at
`0800357`, to [complete local dominance](2026-12-13-poset.md) at
`6963e17`. Their implementation and negative examples are included by
ancestry. The public [entailment theorem](../lean/Subtail/TLCA16.lean)
uses the original decision. The new benchmark covers only promotion tests.

## Lessons from the other branches

For each non-ancestor, compare changed paths from its merge base and look
for the file contents in the candidate and its history. Eighteen have all
changed blobs in history. Two have only a distinct workflow. Six contain
distinct Lean sources. Preserve all 26 histories. The other 39 non-default
heads are candidates for retirement only after integration, release of the
relevant ownership, an exact tip check and a fresh check for dependencies.

The following checks used source blobs from the listed tips, compiled
separately against the Lean 4.33.1 modules of `c4db328`. Each passing module
also passed kernel replay. This tests compatibility without taking over
reserved sources. The [original dispositions](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/notes/2026-09-19-reconciliation-37.md)
and [submission review](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/notes/2026-09-20-submission-review.md) remain in history.

* **One trace for every observer.** At [`10f1c989`](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/10f1c9892a6fd24f37c9d754a4e04cee5fc15d1a/lean/Subtail),
  `RankQueryReconstruction` and `RankQueryReconstructionFamily` passed.
  Record the labelled edges and controls of one generator run. Pair its
  controls with each observer's control, projecting back to the same
  trace at every step. Induction on the observer list gives
  `accepts_bundle_iff`. All observers see one common trace. Independent
  existential traces would permit inconsistent paths.
  The proposed conversion back to a reference in
  `RankQueryReconstructionGenerator` failed elaboration, first at line 35.
  Its `trace_rebuild_first_return` is therefore unverified at this pin.
  The main proof uses [RankQuerySound](../lean/Subtail/RankQuerySound.lean).
* **Count physical marks.** [`RankQueryMarks` at `da032fc8`](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/da032fc89da5f54a825b8114dac659d41ee96ebb/lean/Subtail/RankQueryMarks.lean)
  passed. Under `FamiliesBound`, take the variables, two anchors and both
  ends of at most sᵢ + 1 segments per family. Filtering to the graph and
  removing duplicates preserves each in-range mark. The total is at most
  the variable count plus 2 + 2 Σᵢ(sᵢ + 1), even when cursors coincide.
* **Path transport.** [`RankQueryRunTransport` at `8d6b9522`](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/8d6b9522b69e2fddcdff9cda12d22c45910826be/lean/Subtail/RankQueryRunTransport.lean)
  passed. A simulation preserving permission and moves transports runs by
  induction. Acceptance also needs the initial and final controls preserved.
  Restricting those lists alone preserves runs at fixed endpoints.
  [`RankQueryPortalTransport` at `7d5c6b3c`](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/7d5c6b3cd81aa9f77f741e3dc5d684b857d4daa8/lean/Subtail/RankQueryPortalTransport.lean)
  passed. The portal test plus the actual edge and both colour equations
  give a one-edge run. The main proof already supplies the needed transport.
* **A step can start at a forbidden node.** The draft at `8d479c20`
  infers source permission from a bare step. Take an end vertex with
  a K₀ edge to a non-end vertex, a single looping control, and no flags,
  bad states or masks. The destination passes the test. The source
  cannot start a run. The [two-vertex Lean example](../experiments/finish_step_counterexample.lean)
  checks the [earlier counterexample](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/30#issuecomment-5737965530).
  The [corrected theorem](../lean/Subtail/RankQueryFinishFacts.lean)
  uses a run for the two endpoint permissions. The `098a0bdc` and
  `881d4bee` tips add no missing mathematical sources. Their isolated
  workflows duplicate coverage in the [Lean checks](../.github/workflows/lean.yml).
* **Regular countermodels.** [The producer at `049aa110`](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/049aa110cf13688d4058b1cbecf80aa0fc3a7fb6/lean/Subtail/RegularCountermodelProducer.lean)
  uses the bottom/product decision to return no model precisely for
  entailment. Otherwise it finds a separating word, builds a finite graph
  and restricts the normalized valuation to the original variables.
  `modelForWord_correct` preserves that very word. `RegularLanguageGraph`,
  `RegularCountermodelProducer` and its audit passed. The audit reported
  73 declarations. The producer depends on classical choice. A finite
  graph can denote infinite trees. The [author handoff](https://github.com/mhenglein/TLCA-16-subtype-entailment/issues/68#issuecomment-5754530885)
  remains pending. The branch retains all seven files. Decoration as a
  certificate, finite-tree guarantees and verification of Python and JSON
  remain separate obligations.

## Outstanding work

The [September checklist](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/research/COMPLETION.md) and issue 63 describe
a past checkpoint. [Current status](../research/status.md) and the linked issues
track the remaining decisions and research. Issue 37 coordinates work.
The paper and source are public. Publication here does not change the
authors, licensing terms or release tags. Work in other people's local
checkouts was outside this review.
