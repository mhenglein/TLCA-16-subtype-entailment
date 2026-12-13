# TLCA 16 · Subtype entailment

**Yes. Subtype entailment is decidable for bottom, top and one covariant binary product.** Variables may denote infinite trees, even trees with infinitely many distinct subtrees.

[Original question](https://tlca.di.unito.it/opltlca/problem16.pdf) · [Paper (PDF)](output/pdf/subtail-paper.pdf) · [LaTeX](output/pdf/subtail-paper.tex) · [Lean theorem](lean/Subtail/TLCA16.lean) · [Proof map](paper/lean-map.md) · [Review](reviews/2026-12-13.md)

## Why does top matter?

Is **⊤ ≤ ⊤ × ⊤**? No. The left root is top and the right root is a product. Replacing top with an infinite tree of products would turn the two sides into the same tree.

The decision procedure asks two questions at every address. Is the label different from bottom? Is it different from top? Each question gives a problem without top. [Section 14](paper/manuscript.md#14-adding-an-explicit-top-element) proves that a counterexample in either problem lifts to a counterexample in the original one, provided both sets of constraints are consistent. If either is inconsistent, every query follows.

The harder part is [deciding the problem without top](paper/dependency-map.md). A failed inequality has a finite address where the trees disagree. The proof turns the search for such an address into two finite tests, without assuming a bound on its length.

## Verify the result

Use [Lean 4.33.1](lean/lean-toolchain) with Lake. From the repository root, run

```sh
cd lean
lake build
lake env leanchecker Subtail
lake env lean Examples16.lean
```

[Ten examples](lean/Examples16.lean) exercise the decision procedure. [Verification guide](lean/README.md) · [Build the paper](paper/README.md#reproduce-the-paper) · [Manuscript](paper/manuscript.md) · [Solver examples](examples/README.md)

| Signature | Valuations | Correctness theorem |
|---|---|---|
| ⊥, ⊤, × | Arbitrary trees | [TLCA16.entailsCheck_correct](lean/Subtail/TLCA16.lean) |
| ⊥, × | Arbitrary trees | [EntailmentDecision.entailsCheck_correct](lean/Subtail/EntailmentDecision.lean) |
| ⊥, × | Finite trees | [FiniteTreeDecision.entailsCheck_correct](lean/Subtail/FiniteTreeDecision.lean) |

All three take finite lists of inequalities and a query between finite expressions. The result is a total Boolean. The search can be expensive. A timeout gives no mathematical answer.

[Sources and credits](HISTORY.md) · [Research results and open questions](STATE.md) · [Contributing](CONTRIBUTING.md)

[![Lean verification](https://github.com/mhenglein/TLCA-16-subtype-entailment/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/mhenglein/TLCA-16-subtype-entailment/actions/workflows/lean.yml)
