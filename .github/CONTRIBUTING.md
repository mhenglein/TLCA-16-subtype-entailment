# Contributing to TLCA 16

Start with [the problem](../research/problem.md), [current results](../research/status.md), [the research tracker](../research/README.md) and [claims and evidence](../research/claims.md). Use the [archive](../research/archive.md) for historical plans and earlier checks. The [Lean guide](../lean/README.md) gives the proof entry points and pinned toolchain.

For a new route, reuse or complete [the proof-outline template](../research/templates/proof-outline.md)
before substantial supporting implementation or formalization. Exact definitions
and named gaps are required from the beginning; a cheap counterexample search
need not wait for a complete outline. New Lean work needs a specific semantic
risk, disputed implication, or stable critical dependency to resolve; existing
checks remain maintained. See [the operating rules](../AGENTS.md).

## Pick and claim work

1. Find an untried approach or a useful next step in a tried record. Read its history before repeating work.
2. Read the [open tasks](../research/status.md#remaining-work), [file reservations](../research/status.md#active-work-and-file-ownership) and recent issue comments. Before nontrivial work, post a [scope claim](../AGENTS.md#issue-first-coordination-and-file-ownership) on the issue that covers the task. Create a linked issue only for distinct work.
3. Agree ownership, then update `research/approaches.json` to `active` through the integrator. Work on a named branch in a separate worktree. Only the owner-authorized integrator publishes reviewed and checked contributions to `main`; a pull request is optional when direct integration is authorized.
4. Post progress, blockers and handoffs in the owning issue. Release paths explicitly when work completes or stops, and update the active-work record. A queued task or an old timestamp does not reserve or release files.

Names in the tracker identify current owners. Historical authors belong in dated attempt entries. An unassigned record is not a commitment by any collaborator.

Retrieve a record without changing files:

```sh
python3 scripts/research_index.py --lookup Q003
python3 scripts/research_index.py --lookup C045
python3 scripts/research_index.py --lookup A017
```

The JSON contains the canonical source and content; A records also include
current execution metadata. Follow linked proof and experiment records for
exact evidence. The lookup is navigation, not a verifier of mathematical claims.

## Coordinate shared work

Use the issue that owns the task for coordination. If several issues share
files or interfaces, agree on one coordinating issue and link it from the
others. Check prior claims and handoffs on all related issues, including
closed ones. Resolve overlaps explicitly before writing.

Name one owner-authorized integrator for the shared scope. Record the session,
authority, base commit, exact paths and release condition there. Keep one
writer per path and follow the [integration rules](../AGENTS.md#single-integrator-lease-and-shared-paths).
When work ends or pauses, record the checked commits, evidence, remaining
work and which paths are released. Closing an issue leaves other reservations
in force.

## Record every attempt

Append a dated entry to the approach record, including unsuccessful or inconclusive attempts. Use [the attempt template](../research/templates/attempt.md). Include the exact statement, assumptions, proof or command, result, evidence, and what the result does not show.

- New approaches get the next unused A ID and a record in `research/approaches/`.
- Claims use C IDs in `research/claims.md`. Keep mathematical status separate from activity status.
- Experiments use E IDs in `experiments/README.md`. Record seeds, input coverage, state or length caps, output paths, and the commit used.
- Add original sources to `papers/` without rewriting them; record source, date, and checksum.
- Keep scratch runs in ignored `tmp/`. Save supporting proofs in `notes/` and link them from the relevant approach. Use immutable links for superseded drafts and logs.

Do not erase a failed argument after finding a repair. State what failed and link to the replacement. A new run should record whether it repeats an existing experiment or tests a new hypothesis.

For lookup, give each C/E record its lowercase explicit ID anchor followed by
a `###` heading. Use `####` for subsections inside the record; a `##` heading
ends the record group. Q filenames and first headings must share the same ID.
Keep the full proof in its linked note when the central entry is only an index.

## Finish or pause a session

Update the central registry with the current status, outcome, owner, evidence, and one next step. If blocked, say exactly what is missing. If stopped after a limit, record UNKNOWN and the limit. If a claim changed, update its individual ledger and Q lookup entries in the same commit, correct known original entry points, and record which dependent uses were checked or remain unaudited.

Issues are for discussion and coordination. Approach metadata is the source for current research status; evidence files establish what was actually done. Do not infer a proof from a closed issue or a passing test.

## Verify a contribution

Run from the root of a full Git clone with Python 3.11 or newer. The index checks archived evidence against its original Git tree.

```sh
python3 scripts/research_index.py
python3 scripts/research_index.py --check
python3 -m unittest discover -s scripts -p 'test_research_index.py'
git diff --check
```

The first command rebuilds the dashboard from the registry and conjecture records.
CI checks that it is current, referenced files exist, and the results included
in its workflow reproduce. The checker also rejects unregistered A/C/E/Q
references, duplicate record IDs, and broken explicit ID anchors. It does not
validate web URLs, other heading anchors, or mathematical claims.

For organization-only changes, the checks above are enough. If the border checker or its experiment suite changes, also run `python3 experiments/run_experiments.py`. Run the experiment commands relevant to the changed files; see the
[experiment index](../experiments/README.md). For Lean changes, run
`python3 scripts/check_lean.py` with Lean 4.33.1 installed. This builds the
proofs, replays compiled declarations, audits axioms, and checks agreement
with Python. It rejects unexpected axioms in the named dependency closures.

When a mapped result changes, follow the [Imprimatur checks](../imprimatur/README.md).
Review the statement and definitions against the paper before updating any
hashes in the [separate reference file](../imprimatur/statements.tex).

Separate implementation checks, ordinary mathematical review, and formal verification. For a new theorem, ask a reviewer to check the argument independently, with exact construction definitions, quantifiers, imported theorem hypotheses, and both directions of any claimed reduction. For a
new witness or counterexample, provide a small input and an independent
checker where possible. State whether a result has a written proof, a Lean
proof, or only bounded evidence. A binary formalization must not be described
as covering every finite alphabet. Keep every unproved hypothesis explicit.

## File ownership

| Material | Canonical location |
|---|---|
| Current approach status, owner, next step | `research/approaches.json` |
| Current scientific frontier and route overview | `research/status.md` |
| Earlier plans, superseded checks and logs | [Archive](../research/archive.md) |
| Exact open hypotheses, assumptions, and discriminating tests | `research/conjectures/Qxxx.md` |
| Readable dashboard | Generated `research/README.md` |
| Dated successes, failures, and inconclusive attempts | `research/approaches/Axxx.md` |
| Exact claims and mathematical status | `research/claims.md` |
| Experiment commands and coverage | `experiments/README.md` |
| Executable checks | `experiments/` |
| Lean definitions and proofs | `lean/` |
| Compact reproducible outputs | `results/` |
| Sources and provenance | `papers/` |
| Working analysis | `notes/` |
