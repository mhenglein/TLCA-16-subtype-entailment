# Deciding subtype entailment for bottom, top and binary product

[Paper (PDF)](../output/pdf/subtail-paper.pdf) · [Editable LaTeX](../output/pdf/subtail-paper.tex) · [Source ZIP](../output/pdf/subtail-paper-source.zip) · [Proof dependencies](dependency-map.md) · [Lean declarations](lean-map.md) · [Module imports](imports.md)

[Statement review](review.md) · [Sources and credits](credits.md)

Start with the example in Section 1. Section 14 proves the result with top by reducing it to the bottom/product decision of Theorem 1.1. For the core argument, read Sections 2–4 on separation, Sections 5–9 on finite paths and Section 10 on infinite continuations. Section 13 treats finite trees separately.

[Theorem 14.4 in Lean](../lean/Subtail/PaperTrees.lean#L382) quantifies over partial trees. Totalization repeats the last leaf label on extensions. Pruning recovers the original nodes. Lean checks both identities, the order and the four-query decision. The [statement review](../notes/2026-12-15-paper-correspondence.md) covers all 30 numbered results. [Section 12 in Lean](../lean/Subtail/Section12.lean) checks the semantics, space costs and both complexity transfers. Each transfer takes one [cited result](../notes/2026-12-15-section12.md) as a hypothesis.

The closing complexity table uses [the infinite-tree transfer](../notes/2026-12-14-space-70.md) and [the finite-tree proof](../notes/2026-12-14-finite-70.md). These are written arguments. [Lean](../lean/Subtail/Complexity70.lean) checks selected reductions and the short counterexample description.

## Reproduce the paper

Edit the [LaTeX source](../output/pdf/subtail-paper.tex) directly. It includes the
formatting and bibliography used by the released PDF. Build it directly from a
clean checkout with Tectonic 0.17.0 and the fixed date used for reproducible PDF
metadata.

```sh
mkdir -p tmp/paper
SOURCE_DATE_EPOCH=1797110400 tectonic output/pdf/subtail-paper.tex --outdir tmp/paper --reruns 2
```

This writes `tmp/paper/subtail-paper.pdf`. Tectonic may download standard packages on its first run. If you downloaded the [source package](../output/pdf/subtail-paper-source.zip), unpack it and run the following command in the extracted directory. The included `references.bib` is also suitable for importing citations.

```sh
SOURCE_DATE_EPOCH=1797110400 tectonic subtail-paper.tex --reruns 2
```

When changing a reference, also update the [bibliography record](references.bib). To publish a revision, commit the source and build scripts first. Then run these commands with Python 3.11 or later and Tectonic.

```sh
python3 paper/build.py
python3 -c 'from scripts.reproduce_release import paper_artifacts; paper_artifacts()'
```

The builder checks the LaTeX, bibliography, result maps, examples and linked Lean sources. It compiles in a fresh directory. The second command checks the PDF, source ZIP and [manifest](../output/pdf/subtail-paper-manifest.json) against the committed inputs. Publish all three with the source.

[Lean verification](../lean/README.md) runs separately. The [previous Markdown source](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/14941434c77240482d65734970e1fdc144bc29be/paper/manuscript.md) is preserved for older reviews.
