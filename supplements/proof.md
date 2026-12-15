# Preservation of terminal budgets

[Single-start proof](../lean/Subtail/TerminalBudgetPilot.lean) · [Multiple starts](../lean/Subtail/TerminalBudgetStarts.lean) · [Review and commands](../notes/2026-12-15-c030-budgets.md) · [Project](../README.md)

From the repository root run `python3 -I supplements/replay.py` with Python 3.11 or newer and the project’s pinned Lean 4.33.1 on PATH. This independent check compiles the imported sources in a temporary directory, runs a fresh kernel replay and checks the dependencies of every declaration in the supplement. It leaves the main import list unchanged.

## Original research note

The historical note below describes the single-start proof and its original checks. The optional Lake modules now include the same source and a separate result for a set of starts. For that result, read the [shared-model argument](../notes/2026-12-15-c030-budgets.md#a-set-of-starts).

Codex Cloud, base 7906cf948cedf44908c5fa73d134cadc6b55ad31.

## Route before implementation

Forward from the direct arbitrary-tree construction. For every finite binary
Instance I with TerminalFinal I compare I with SummaryAutomaton.summaryInstance
on constraints I and the a,v copies of its single start. Target equivalence of
Necessary and Sufficient at each unchanged w,L,D and hence identical least
successful L+D whenever defined. Existing satisfiability and summary code
lemmas supply the global bit and the observations. Open steps here are to
classify balanced paths, lift through defined runs, identify Danger and forced
roots, catch the first missing transition at b, and intersect the two copies
in the correct order. Exact sets strengthen the required observations.
Stress cases are asymmetric flags, empty and diagonal cuts and failure followed
by another letter. A failure of this route would concern this quantitative
transfer only. It would give no undecidability argument.

## Result and readback

Lean-checked locally on branch codex/tlca16-c030-budget-pilot. No open
saturation premise. The September 5 construction and September 19 review
(§§5,8) already give the mathematical argument. The new contribution is a
proof for the production Lean summary and budget definitions, including the
exact relationship to reversed cuts. No ledger status change is made here.

* Existing C030 supplies TerminalRealization.constraints, its actual a,v,b,
  nonfinal_of_nonempty_run and realization_satisfiable over arbitrary trees.
  Existing SummaryAutomaton.summary_stateAt, code_safe, code_final and
  code_unflagged expose the two Pop relations, global satisfiability bit,
  Danger, ForcedConflict and ordered intersection. No separation equivalence
  is used to infer budget transfer.
* New in Subtail.TerminalBudgetPilot, eps/down/up unpack the concrete list.
  bal proves that balanced paths are identities or directed flags. Two
  nonidentity edges cannot compose. A push ends at v, which cannot reach an
  a-pop by a balanced path. Reversal uses balanced_reverse_iff. forward and
  backward induct on any defined run, using terminality for lower clauses.
  summaryIntersection compares the first list at u with the second at z,
  for ANY two defined runs from the start, even through bad states. Their
  intersection is nonempty iff the first endpoint flags the second. Neither
  symmetry nor an order between the two word lengths is needed.
* denied and forced compute the actual roots. danger shows reverse pops from
  a denial add nothing. dangerHit and conflict recover bad and nonfinal at
  defined endpoints. failed uses pop_snoc_iff to reach b on the first missing
  letter. defined inducts on prefix length under summary safety. Later empty
  sets cannot repair an earlier failure. safety therefore compares all cuts,
  including zero. Pointwise finality is needed only on defined runs.
* admissible and flags give necessary and sufficient at identical w,L,D.
  For n = |w|, reversed converts m,d in border_lab.py (d is its b) to
  i = n-m, j = n-d. The letters match by reverse_occurrence_iff and the
  period is m-d. The argument includes overlaps, diagonal and empty borders.
  reverseBudgets also uses the existing suffixBound_iff_reverseSuffixBound.
* successful and minimum quantify over all words and splits of the exact
  total. minimum_eq compares numerical values. commonMinimum proves existence
  exactly on witness existence by C018 witness_implies_sufficient_lrs,
  strong induction on a successful total and sufficient_implies_witness.
  There is no default budget on an empty success set.

## Checks and limits

Official Linux Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6).
From lean/, measured real times on the temporary clone. Dependency build
of +Subtail.SandwichPredicates +Subtail.TerminalRealization and
+Subtail.SummaryAutomaton passed in 4.475 s. Final checks on Lean SHA-256
638ce1a40266a453ce59ddb967727ebe893b55ccb6027e03f2524fd7a178778c

* lake build +Subtail.TerminalBudgetPilot passed in 1.262 s with cached
  dependencies. Only inherited StackReachability and CanonicalReachability
  linter warnings appeared.
* lake env leanchecker Subtail.TerminalBudgetPilot passed in 0.716 s.
* lake env lean --stdin passed in 0.392 s with import Subtail.TerminalBudgetPilot,
  open Subtail.TerminalBudgetPilot and both #check and #print axioms for
  bal, danger, forward, backward, intersection, summaryIntersection, dangerHit,
  conflict, failed, safety, admissible, flags, necessary, sufficient, successful,
  minimum, minimum_eq, commonMinimum, reversed and reverseBudgets. Only propext,
  Quot.sound and (for some declarations including the transfers) Classical.choice.
  No new axioms or admitted proofs.

One read-only Codex sub-agent inherited context and reviewed the core source
before the final summaryIntersection and minimum_eq corollaries and formatting.
It reported no single-start semantic gap and ran no tests. Native goals were
unavailable and unused. The Cloud author alone wrote both files.

Remaining scope for #73 review is to check the single-start interpretation
against the ledger and replay these artifacts independently. Instance has
one arbitrary initial Fin k. A simultaneous set of starts would need its own
semantics and proof. No arbitrary-final extension, Python implementation
certification, complexity result or global budget bound is claimed. Full build
and Python comparisons were not run here. No external writes. Coordination,
archival and any integration remain with the requester.
