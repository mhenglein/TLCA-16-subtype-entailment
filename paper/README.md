# Deciding subtype entailment for bottom, top and binary product

[Paper (PDF)](../output/pdf/subtail-paper.pdf) · [LaTeX](../output/pdf/subtail-paper.tex) · [Manuscript](manuscript.md) · [Proof dependencies](dependency-map.md) · [Lean declarations](lean-map.md) · [Module imports](imports.md)

Start with the example in Section 1. Section 14 proves the result with top by reducing it to the bottom/product decision of Theorem 1.1. For the core argument, read Sections 2–4 on separation, Sections 5–9 on finite paths and Section 10 on infinite continuations. Section 13 treats finite trees separately.

[Theorem 14.4 in Lean](../lean/Subtail/TLCA16.lean) uses total address labellings. Once a path reaches a leaf, all longer paths have that label. Section 14.1 shows how to recover the usual domain by pruning below leaves. The proof map separates the checked statements from five ordinary results, including the PSPACE lower bound.

## Reproduce the paper

The editable LaTeX file includes the references and formatting. To compile it directly, run these commands from the repository root with Tectonic 0.17.0.

```sh
mkdir -p tmp/paper
tectonic output/pdf/subtail-paper.tex --outdir tmp/paper
```

This writes `tmp/paper/subtail-paper.pdf`. Tectonic may download standard packages on its first run.

For paper updates, edit the [Markdown manuscript](manuscript.md), [bibliography](references.bib) or [LaTeX header](header.tex). Regenerate and publish the editable LaTeX and matching PDF together. The following commands overwrite the generated files, including direct edits to the LaTeX. Use a full Git clone, Python 3.11 or later, Pandoc and Tectonic.

```sh
python3 paper/check.py
python3 paper/build.py
```

The first command checks the result numbers, cited sources, example calculations and the exact Lean files at their linked commits. The second writes the PDF, LaTeX and [render manifest](../output/pdf/subtail-paper-manifest.json). [Lean verification](../lean/README.md) runs separately.
