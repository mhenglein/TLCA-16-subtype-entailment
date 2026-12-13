# Sources and credits

Jakob Rehof submitted [Problem 16](https://tlca.di.unito.it/opltlca/problem16.pdf) in 1996. The [paper](../output/pdf/subtail-paper.pdf#page=3) explains the use of constraint automata and earlier results by Henglein and Rehof, and Niehren and Priesnitz.

The starting approach goes back to Paweł Urzyczyn in 2003. Fritz Henglein, Jakob Rehof and Marcus Henglein contributed to the research. [Kernel](https://kernel.ai/) supported it. The [original project credits](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/7df2216127d065e952e6b639a4074608df78ba7c/README.md#background-and-contributors) record Fable and Astra's contributions and credit Astra with the original manuscript.

The [31 August 2026 memo](../papers/sep-topfree.pdf) supplies the top-free characterization. Its [checksum](../papers/README.md) identifies the exact source. The [19 September proof](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/c946d86b9e65da2877e0df42c710abbdcb5a4037) decides the bottom/product problem. The [21 September checkpoint](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/a6debdd634a8a50a7cceee5f02d613aa400cfe37) includes the finite-tree proof and the original explicit-top argument. [Earlier research state](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/7df2216127d065e952e6b639a4074608df78ba7c/STATE.md) · [Reproduction record](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/a5c437e80e41108f77f3498bc3599bc877476d4f/results/publication-reproduction-20260921.json)

A related [Lean development](https://github.com/noti0na1/deci-nsse/tree/fc807660204f5cb98b0140a5964ee8aad8e44b28) treats one constructor of arbitrary finite arity and variance. This repository uses a covariant binary product.

Use the [citation metadata](../CITATION.cff) with the specific commit you checked. The repository provides no general license grant. The original sources retain their respective rights.
