# Keeping only maximal pairs for first returns

Ordinary proof, 13 December 2026. A018, #37, #67. Base `e7ea069`.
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

The next checks are to verify the executable loop and the extension equivalence
in Lean, and separate the cost of generating only reachable pairs from the
cost of maintaining maximality. This is an evaluation theorem. Nested preimages
still have large input domains. It changes no decidability or witness bound.
