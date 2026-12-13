# Deciding subtype entailment for bottom, top and binary product

[Paper](../output/pdf/subtail-paper.pdf) · [Source](manuscript.md) · [Proof dependencies](dependency-map.md) · [Lean declarations](lean-map.md) · [Module imports](imports.md)

Start with the example in Section 1. Section 14 proves the result with top by reducing it to the bottom/product decision of Theorem 1.1. For the core argument, read Sections 2–4 on separation, Sections 5–9 on finite paths and Section 10 on infinite continuations. Section 13 treats finite trees separately.

[Theorem 14.4 in Lean](../lean/Subtail/TLCA16.lean) uses total address labellings. Once a path reaches a leaf, all longer paths have that label. Section 14.1 shows how to recover the usual domain by pruning below leaves. The proof map separates the checked statements from five ordinary results, including the PSPACE lower bound.

## Reproduce the paper

Use a full Git clone, Python 3.11 or later, Pandoc and Tectonic. Run from the repository root.

```sh
python3 paper/check.py
python3 paper/build.py
```

The first command checks the result numbers, cited sources, example calculations and the exact Lean files at their linked commits. The second writes the PDF, LaTeX and [render manifest](../output/pdf/subtail-paper-manifest.json). [Lean verification](../lean/README.md) runs separately.
