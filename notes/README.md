# Supporting proofs

The [main paper](../output/pdf/subtail-paper.pdf) and [Lean theorem](../lean/Subtail/TLCA16.lean) stand on their own. These notes cover extensions, implementation details and arguments used by the checks.

## Optional fixed-point solver

Start with [the fixed-point argument](2026-12-13-fixed-point.md). The solver compares possible ends of a path. If one end works for every input where another works, the second can be dropped.

1. [Legal extensions](2026-12-13-live.md) explain why one replacement works for every later input.
2. [Overlapping ranges](2026-12-13-overlap.md) explain why interval comparisons alone can miss a valid replacement.
3. [Finite partial orders](2026-12-13-poset.md) give a complete comparison.
4. [Equal responses](2026-12-13-equality.md) show when fewer tests suffice. The finishing rule needs at most one more test than there are states. With only point queries, even equal responses can force a full scan.

[Reproduce the Lean checks and measurements](2026-12-13-equality.md#reproduce) · [Earlier variants](../research/archive.md)

## Other proofs

- [Finite trees](2026-09-20-finite-tree-reduction.md) and [regular countermodels](2026-09-20-regular-countermodels.md)
- [Hardness](2026-09-20-hr-topfree-transfer-70.md) and [extensions](2026-09-19-post-c081-extensions.md)
- [Rank-query closure](2026-09-17-rank-query-closure-audit.md) and [terminal realization](2026-09-19-c030-independent-review.md)

Use the [claim ledger](../research/claims.md) to check hypotheses, corrections and which statements have Lean proofs.
