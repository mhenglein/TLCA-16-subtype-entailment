# TLCA 16 · Subtype entailment

[Read the paper (PDF)](output/pdf/subtail-paper.pdf) · [LaTeX source](output/pdf/subtail-paper.tex) · [Source ZIP](output/pdf/subtail-paper-source.zip) · [Lean theorem](lean/Subtail/PaperTrees.lean#L382) · [Original question](https://tlca.di.unito.it/opltlca/problem16.pdf)

**Can we decide whether a finite set of subtype inequalities implies another inequality?** Yes, for bottom, top and one covariant binary product. Variables may denote arbitrary trees, including infinite trees with infinitely many distinct subtrees.

The decision procedure reduces the case with top to at most four tests without top. For the latter, it replaces the search for a separating address of unknown length with two finite tests. Lean proves the decision directly for the paper’s trees, including the [conversion between actual nodes and total labels](notes/2026-12-15-paper-correspondence.md).

Jakob Rehof posed the problem in 1996. The starting approach dates to Paweł Urzyczyn in 2003. [Sources and credits](paper/credits.md) describe the contributions of Fritz Henglein, Jakob Rehof, Marcus Henglein and others.

[Entailment is coNEXPTIME-complete](notes/2026-12-14-space-70.md) for arbitrary and regular trees, with or without top. For finite trees it is [coNP-complete without top](notes/2026-12-14-finite-70.md) and coNEXPTIME-complete with top. The complexity results are written proofs with selected Lean checks. [Open questions](research/status.md#remaining-work) include function types without top.

## Why infinite trees matter

Consider the premise **x × ⊥ ≤ x** in the bottom/product language. It forces a left branch that never ends. The query **x ≤ ⊥** fails for that infinite tree. Over finite trees the premise has no model, so the query follows. [Run this example](paper/example.lean).

## Check the proof

With [Lean 4.33.1](lean/lean-toolchain) and Lake, run these commands from the repository root.

```sh
cd lean
lake build
lake env leanchecker Subtail
lake env lean PaperAudit.lean
lake env lean Examples16.lean
lake env lean --run ../paper/example.lean
```

The last command prints `true`, `false`, `false`, `true`. The last two answers are the infinite-branch example.

| Goal | Where to start |
|---|---|
| Read the argument | [Read or build the paper](paper/README.md#reproduce-the-paper) · [Proof outline](paper/dependency-map.md) · [Statement review](paper/review.md) |
| Inspect the formal proof | [Verification guide](lean/README.md) · [Paper-to-Lean map](paper/lean-map.md) |
| Try a query | [Examples and JSON solver](examples/README.md) · [Ten Lean examples](lean/Examples16.lean) |
| Check the terminal realization | [Budget preservation](supplements/proof.md) · [Several starts in one model](notes/2026-12-15-c030-budgets.md#a-set-of-starts) |
| Explore further work | [Results and open questions](research/status.md) · [Optional fixed-point solver](notes/README.md) |
| Check the evidence | [Claims](research/claims.md) · [Research archive](research/archive.md) · [Contributing](.github/CONTRIBUTING.md) |
