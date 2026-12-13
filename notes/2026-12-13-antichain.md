# Keeping only maximal pairs for first returns

Proof and measurements, 13 December 2026. A018, #37, #67. Base `e7ea069`.
This is a forward refinement of the [fixed-point argument](2026-12-13-fixed-point.md).
It changes how we evaluate one preimage. The graph, tests and witness predicate stay fixed.

## Statement

Fix a finite instance I, a nonempty safe reference B and any finite monotone
endpoint test T with domain D, bottom and upward closed acceptance set U.
At each key (old cursor h, first bit a, reverse state q), retain only maximal
**whole pairs** of first and last response tables of legal suffixes.
The resulting check accepts exactly when **one** safe labelled first-return
extension C of B satisfies T. In fact it preserves every lower-bound query at
each key, including queries whose two tables are nonmonotone.

## Construction

Solve the old graph with the entry cut at input x, as in the preceding proof.
These old values depend only on a and x. For any legal suffix at a key, its
pair (R,E) gives the current and last new values for every x in D.
Order pairs by pointwise order on both functions. Write ↓L for all pairs
below some member of a list L. The empty list covers nothing, even bottom.

Start every list empty. In one round, at each key, keep the current candidates
and generate the following additional ones from the previous round.

* If the current state fails the safety check, generate nothing.
* At the old endpoint generate only the last pair (E,E), with the wrap to x.
* Else, for each bit b and state p with transition δ(p,b) = q, take each pair
  at (h.K_b,a,p). Apply the interior rule to its first table, keeping its
  second table. An absent transition contributes nothing.

Discard a candidate if an existing pair dominates it. Otherwise remove all
pairs it dominates and insert it. This keeps an antichain (a set of mutually
incomparable elements). For a control implementation one can discard only
duplicates. Stop when every generated candidate is already covered at its key.

## Why this works

1. **Insertion preserves coverage.** In the discard case an old pair covers the
   candidate. Otherwise the candidate covers every removed pair. Transitivity
   preserves all lower bounds. Each survivor is an original candidate, and
   insertion leaves no comparable pair in the pruned list.
2. **Termination.** The downward closures increase. Every nonterminal round
   adds a previously uncovered pair at some key. There are finitely many keys
   and at most |D|^(2|D|) pairs per key. This bounds strict rounds even with
   repeated cursors. The algorithm need never enumerate that universe.
3. **Soundness.** By induction on rounds each stored pair comes from one
   actual legal finite suffix. A last pair uses the empty tail. An interior
   step prepends one legal emission to one stored suffix. Pruning only deletes.
4. **Completeness.** At termination induct on any finite legal suffix. The
   last pair is covered. For a longer suffix choose one stored pair dominating
   the tail pair by induction. Prepend the same emission. Its legality depends
   on the key and transition alone. The interior rule is monotone in the
   tail pair, so the generated pair dominates the desired one. Closure and
   transitivity finish the induction. Thus the lists represent exactly the
   downward closures of all reachable pairs. In the pruned case they contain
   exactly the maximal reachable pairs, up to order.
5. **Acceptance.** Try each first emission from F(end) consistent with the
   old end state. For a retained pair test E(μR) ∈ U. By soundness and the
   first-return correspondence it has one whole extension, so the cut and
   feedback identity proves sufficiency. Conversely a successful extension
   has a pair covered by some stored (R′,E′) at that same key. Iterating from
   bottom gives μR ≤ μR′ since R ≤ R′ and R′ is monotone. Then
   E(μR) ≤ E′(μR) ≤ E′(μR′). Upward closure proves acceptance. This uses
   monotonicity of the actual dominating response, never of arbitrary guesses.

This includes a one-letter return and cycles without a last step. Such cycles
cannot seed a list. The argument preserves existence, not every suffix word.

## What would break the argument?

With Boolean values ordered false < true, consider the pairs
(constant true, constant false)
and (constant false, identity). Neither wins. Combining the first function
of the former with the last of the latter wins. This is a test of the abstract
order argument, not a claim of reachability on a particular graph. Only a
single dominating pair at the same key justifies deletion.

## Lean result

The [list algorithm](../lean/Subtail/FPMax.lean#L19) proves survival, coverage
and incomparability. Its [loop](../lean/Subtail/FPMax.lean#L130) uses the
finite space of upper bounds only in the erased termination argument.
The [evaluator](../lean/Subtail/FPMaxEval.lean) solves each cut once per
(first bit, input) and materializes the key lists once per round.

* [Exact coverage](../lean/Subtail/FPMaxEval.lean#L116) means that a lower
  bound is covered exactly when one legal suffix realizes it. The two deletion
  policies give identical downward closures, even before assuming safety of B.
* [Common extension](../lean/Subtail/FPMaxEval.lean#L139) proves for either
  policy, under the original safe-reference hypothesis,

  ```lean
  Max.check I T B prune = true ↔
    ∃ C, FirstReturnExt I B C ∧ T.check (prefixGraph I C) = true
  ```

* [Equality](../lean/Subtail/FPMaxEval.lean#L161) identifies the pruned answer
  with the old preimage test on every safe B. The proof of common extension
  is independent of the old scanner. Only this last comparison uses its theorem.

The original construction builds a test independently of B. The new code
evaluates that test on a supplied reference. It can evaluate the outermost
preimage of a nested test, but inner test domains still come from the original
construction. No terminal or entailment procedure has been replaced.

## Proof size

At [9a75c81](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/9a75c81f15a5175c064b86c962ec8bd7328008fb)
the [audit](../experiments/fp_max_compare.lean) follows both types and bodies,
including generated project declarations. It compares the two proofs with the
same extension criterion. The executable left sides differ.

| Proof | Transitive Subtail declarations | Unique to this route |
|---|---:|---:|
| Previous preimage, `FP.pre_correct` | 672 | 32 |
| Reachable pairs, `FP.Max.check_correct` | 698 | 58 |

They share 640 declarations. The new proof costs 26 more (3.9%).
Both modules together add 311 source lines on this branch. The executable,
antichain and coverage results use `propext` and `Quot.sound`. Correctness
and equality additionally use `Classical.choice`, as in the earlier proof.

## Runtime

[Benchmark](../experiments/fp_max_bench.lean) and [raw timings](../experiments/fp_max_timings.csv).
Lean 4.33.1 interpreter on Apple M4 Max. Each timed call includes solving
the old graph and checking acceptance. Input construction, safety checks,
timing output, separate survivor counts and Lean startup are outside the timer.

| Input | Original scanner | Reachable, duplicates removed | Reachable, maximal only |
|---|---:|---:|---:|
| Six Boolean checks together | 13,747 ms | 15.04 ms | 15.34 ms |
| Three-state Finish on 00 | unmeasured | 3,611 ms | 4,165 ms |
| Five states, 2 comparable pairs | unmeasured | 13.12 ms | 12.08 ms |
| Eight states, 5 comparable pairs | unmeasured | 75.88 ms | 37.35 ms |
| Twelve states, 9 comparable pairs | unmeasured | 473.75 ms | 80.05 ms |

Times are medians. The original scanner ran three rounds on the six Boolean
cases from [the earlier experiment](../experiments/fp_cases.lean), excluding
the base-only control. Both reachable modes ran five rounds, alternating
order, averaging ten calls per Boolean case and one per other case per round.
For the six-case row, sum the per-case times within each round before taking
the median. Times varied with machine load. The original two-letter cycle
alone took a median 12.57 s. The original scanner was not run on the large
domains. Even the three-state Finish has 128^256 possible pairs.

The two reachable modes use the same expansion, cut cache and stopping rule.
The duplicate-only control also stops at downward coverage, so it need not
enumerate every exact pair. Only the deletion comparison changes. The six
small cases gain most from avoiding arbitrary table guesses and sharing old
solutions. Pruning gave no consistent advantage there or on Finish.

In the branching examples the reference is 0. On 010, the last reverse state
can be any state from 3 through k−1. The test propagates that state backwards
and accepts only the greatest. At cursor 0, first bit 1 and state 2, the
control retains k−3 distinct pairs. Pruning retains one. The twelve-state
case was about 5.9 times faster by the ratio of medians. These examples
intentionally favour pruning. A large set of incomparable pairs can survive.

## Reproduce

From the repository root, run

```sh
cd lean
lake build +Subtail.FPMaxEval +Subtail.FPTerminal
lake env leanchecker Subtail.FPMax
lake env leanchecker Subtail.FPMaxEval
lake env lean ../experiments/fp_max_compare.lean
lake env lean --run ../experiments/fp_max_bench.lean paired 5
lake env lean --run ../experiments/fp_max_bench.lean original 3
```

The benchmark also checks mixed witnesses, a nonmonotone guess, incomparable
survivors, duplicates, overlap, ungrounded cycles and blocked states.
The open question is how to avoid enumerating all inputs of an inner test
while keeping the same whole-suffix guarantee. No smaller witness bound follows.
