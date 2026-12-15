# Proof dependency map

Theorem 14.4 reduces the question with top to Theorem 1.1. The graph below
shows how the bottom/product decision works. See the [paper](../output/pdf/subtail-paper.pdf)
and the [declaration map](lean-map.md) for precise statements.

```mermaid
flowchart TD
  A[Finite bottom/product expression constraints] -->|Lemma 2.1 exact naming| B[Normalized variable query]
  B -->|Lemma 3.1 canonical model; Lemma 3.2 finite stack summaries| C[Finite separating address]
  C -->|Lemma 3.3 exact ordered cuts| D[Finite flagged summary instance]
  D -->|Lemma 4.1 all-state absorption; Lemma 4.2 safe extension| E[Two complete cases]
  E --> T[Terminal finals]
  E --> I[Safe cyclic continuation]
  T -->|Lemma 5.1 border rank; Lemma 5.2 milestones| R[At most k-2 first returns]
  R -->|Lemma 6.1 exact graph surgery| Q[One-entrance directed strip]
  Q -->|Theorem 7.1 joint finite preimage| U[Queries pulled back through first returns]
  U -->|Lemma 8.1 finishing; Lemma 9.1 semantic unwind| V[Finite query on one-letter graphs]
  V -->|Theorem 9.2| J[Terminal Boolean]
  I -->|Lemma 10.1 periodic monitor; Lemma 10.2 finite extraction| K[Finite cycle and reverse-monitor search]
  K -->|Theorem 10.3| L[Infinite-branch Boolean]
  J --> N[Negate disjunction]
  L --> N
  N -->|Lemma 2.1 and Lemma 3.3| Z[Theorem 1.1 / C081 original entailment]
```

The difficult dependency is Theorem 7.1: semantic coverage and reconstruction of an
entire conjunction using a common generator. Bounding each path separately
without preserving the common strip would not prove it.

The explicit numerical `ClosureFor` bound, old C080 `F(k)`, C030 converse,
Q004 computability corollary and historical shortening conjectures are **not
premises** of this route. The checked `RankQuerySemanticUnwind` avoids the
stronger quantitative hypothesis. Finite native tests, CI status and agreement
between reviewers are evidence records, not edges replacing a mathematical proof.

The [generated import closure](imports.md) lists the actual source modules
reachable from all three decisions. It is a different object: imports
may carry unused theorems and fixture definitions. The full default `Subtail`
aggregator also retains exploratory results. Use declaration-level dependency
and axiom audits to identify proof dependencies; do not infer them merely from
an import edge.

## Finite-tree consequence

The arbitrary theorem above remains a dependency; the finite extension does not
replace its terminal argument.

```mermaid
flowchart TD
  N[Normalized bottom/product input] --> A[Finite reverse-pop epsilon NFA]
  A --> G{Consuming cycle?}
  G -->|yes; Lemma 13.2| V[Forced infinite growth; no finite model]
  G -->|no; Lemma 13.1| B[Every consumed word has length below n]
  B -->|Lemma 3.2 minimum-stack factorization| C[Every finite-seed closure is finite]
  C -->|Lemma 3.1 separating canonical model| E[Finite and arbitrary entailment agree]
  V --> T[Theorem 13.3: growth or arbitrary entailment]
  E --> T
  D[Theorem 1.1 arbitrary-tree decision] --> T
  T -->|finite-preserving exact naming| F[Theorem 1.2 / C085 finite-expression decision]
```

Theorem 1.2 has an unconditional Boolean endpoint. [PaperModels](../lean/Subtail/PaperModels.lean)
states Theorem 13.3 and Corollary 13.4 directly and checks the normalized
finite satisfiability decision. The bound on a seeded closure depends on the supplied seed word, so
this graph implies no new global shortest-witness estimate.

## Explicit-top decision and hardness

[Theorem 14.4](../lean/Subtail/PaperTrees.lean#L382) uses the paper’s partial trees.
Each step below has a checked proof.

```mermaid
flowchart TD
  R[Partial bottom/product/top trees] <-->|Totalize and prune| L[Persistent labels]
  L -->|Lemma 14.1| P[Covering prefix-closed language pairs]
  E[Finite explicit-top expressions] -->|Compile both projections| S[Positive and negative top-free systems]
  S --> H[Least forced-top languages]
  H -->|Lemma 14.2; Lean language core| I[Right ideals, containment and exclusion]
  I -->|Lemma 14.3; Lean language core| U[Every projected model lifts under opposite SAT]
  P --> V[Source SAT and query decomposition]
  U --> V
  S --> Q[At most four C081 calls]
  V -->|Theorem 14.4| D[Explicit-top arbitrary-tree decision]
  Q --> D
```

The forced-top family is not enumerated at runtime. Neither projection alone
reflects source entailment; the opposite-SAT premise and vacuity gates matter.

C087 is separate from this graph: HR98's binary CLOSED-UNIV source reduces
by logspace marker coding to the bottom/product problem (Theorem 12.3). Its
positive direction covers all valuations; its negative direction constructs
one regular countermodel. It gives no finite-tree hardness because every
reference model is infinite, and no full-input PSPACE upper bound.
[PaperAutomata](../lean/Subtail/PaperAutomata.lean) checks the reduction on
edge lists. [Section 12](../lean/Subtail/Section12.lean) proves the
logspace cost and hardness transfer from binary CLOSED-UNIV. For the constant-free
fragment, a [polynomial guarded translation](../lean/Subtail/Section12Upper.lean)
gives Proposition 12.1 from the restricted target bound. Both
[literature premises](../notes/2026-12-15-section12.md) are explicit.

## Reading paths

For the theorem: manuscript Sections 1–4, then 11. For the central construction:
Sections 5–9 in order. For the other branch: Section 10. For independent checking:
start with the literal witness predicate (3.4), the finite query grammar in 7.1,
and both directions in 7.7–7.8 before comparing the declaration map.
For finite trees, read Sections 1–3 and 13, retaining Theorem 1.1 as the complete
arbitrary-tree subprocedure.

The chronological `notes/` and approach histories remain discovery records.
They contain false strengthenings, conditional claims and older open gaps.
Their preservation does not make them assumptions or conclusions of C081.
