# TLCA 16 · Subtype entailment

[Read the paper (PDF)](output/pdf/subtail-paper.pdf) · [Editable LaTeX](output/pdf/subtail-paper.tex) · [Lean proof](lean/Subtail/TLCA16.lean) · [Original question](https://tlca.di.unito.it/opltlca/problem16.pdf)

**Can we decide whether a finite set of subtype inequalities implies another?** Yes, for bottom, top and one covariant binary product. Variables can denote arbitrary trees, including infinite trees with infinitely many distinct subtrees. Lean checks the decision procedure against this tree semantics.

**What is new?** The proof reduces the problem with top to at most four decisions without top. For the latter, it turns the search for a separating address of unknown length into two finite tests. An [optional fixed-point solver](notes/2026-12-13-poset.md) now recognizes every locally dominated response on a finite partial order.

Jakob Rehof posed the problem in 1996. The starting approach goes back to Paweł Urzyczyn in 2003. [Sources and contributions](HISTORY.md) credit Fritz Henglein, Jakob Rehof, Marcus Henglein and earlier work.

**What remains open?** The exact complexity and the case of function types remain open here. The [lower bound](research/claims.md#c087) covers arbitrary and regular bottom/product trees. A timeout leaves the answer unknown.

## How the proof handles top

Is **⊤ ≤ ⊤ × ⊤**? No. The left root is top and the right root is a product. Replacing top by an infinite tree of products would make the two sides identical.

Instead, record which addresses have a label other than bottom and which have a label other than top. [Section 14](output/pdf/subtail-paper.pdf#page=29) shows how a counterexample in either projection lifts when both projected constraint sets are consistent. If either is inconsistent, every query follows.

[Proof outline](paper/dependency-map.md) · [Paper-to-Lean map](paper/lean-map.md) · [Statement comparison and review](reviews/2026-12-13.md)

## Verify the result

Use [Lean 4.33.1](lean/lean-toolchain) with Lake. From the repository root, run

```sh
cd lean
lake build
lake env leanchecker Subtail
lake env lean Examples16.lean
```

| Signature | Valuations | Correctness theorem |
|---|---|---|
| ⊥, ⊤, × | Arbitrary trees | [TLCA16.entailsCheck_correct](lean/Subtail/TLCA16.lean) |
| ⊥, × | Arbitrary trees | [EntailmentDecision.entailsCheck_correct](lean/Subtail/EntailmentDecision.lean) |
| ⊥, × | Finite trees | [FiniteTreeDecision.entailsCheck_correct](lean/Subtail/FiniteTreeDecision.lean) |

[Ten examples](lean/Examples16.lean) · [Verification guide](lean/README.md) · [Build the paper](paper/README.md#reproduce-the-paper) · [Solver examples](examples/README.md) · [Results and open questions](STATE.md) · [Contributing](CONTRIBUTING.md)

[![Lean verification](https://github.com/mhenglein/TLCA-16-subtype-entailment/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/mhenglein/TLCA-16-subtype-entailment/actions/workflows/lean.yml)
