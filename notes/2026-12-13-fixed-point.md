# First returns by finite local fixed points

A018, #37, #67. Alternative argument on top of the graph surgery in [Section 6](../paper/manuscript.md#6-prefix-graphs-and-the-exact-first-return-extension). This note concerns the terminal decision. It does not claim a new proof for the full query language of Theorem 7.1.

## The question

For a nonempty safe reference B, write P(B) for its coloured prefix graph, e for its last vertex and F, S, K₀, K₁ for its four outgoing directions. A **test** consists of a finite partially ordered set D with bottom, a local rule f(c,row) in D monotone in the four entries of row, and an upward closed accepting subset U of D. A missing edge reads bottom. Use the least simultaneous solution

    d(v) = f(colour(v), l ↦ d(v.l)).

Accept if d(e) belongs to U. All data are finite tables. Starting at bottom gives the least solution, since a strictly increasing sequence cannot repeat a value. Products, powers and predicates on a finite set are ordered pointwise.

**Uniform first-return lemma.** From I and a test T alone one can effectively form another test Pre(T). For every safe B, Pre(T) accepts P(B) if and only if some single safe first-return extension C of B has T accepting P(C).

This is an endpoint test. It does not preserve arbitrary identities of named path endpoints. It retains all the old vertices and edges, including distinctions between vertices of the same colour. The number of *coordinates per vertex* is independent of B.

## Proof for one extension

Fix its first letter a. Write x for a proposed value at the first new vertex. Cut all incoming edges from the old graph to that vertex, supplying x on them. By Lemma 6.1 those edges are S and K_a at e. Recolour e by setting next to a and end to false. Solve the remaining old equations from bottom, for each x in parallel. Call the resulting old values A(v,x). They are monotone in x by induction on iteration.

The extension is given by the walk from F(e) along K edges for its emitted bits, ending on the first positive hit of e. Let h be the current old cursor and q the current reverse state after an emission. The new colour has state q, mask equal to the union of the mask at h and the flag column of q, root false, and next equal to the next bit b or END. Check the reverse transition on emission, exclude Bad, and require q absent from the new mask. These are exactly (6.1) and (6.2).

For an interior new vertex apply f to this colour and to

    F ↦ A(h,x),  S ↦ y,  K_b ↦ y,  K_(1-b) ↦ A(h.K_(1-b),x),

where y is the value of the following vertex. At the last vertex h=e use

    F ↦ A(e,x),  S ↦ bottom,  K_a ↦ x,  K_(1-a) ↦ A(e.K_(1-a),x).

Call the last output E(x). Working backwards gives the first output R(x). Both are monotone. A one-letter return has R=E and still uses x on the wrap. Let r be the least fixed point of R. The answer is E(r) in U.

Indeed plugging r into A and the backward computation solves every original equation. In any pre-fixed assignment (every computed value is at most the assigned value), put z equal to its first new value. Then A(v,z) is at most the old assignment by leastness. Backward induction bounds all new outputs by their assigned values. In particular R(z) ≤ z, hence r ≤ z. Monotonicity bounds the entire plugged solution by the assignment. This proves leastness including all excursions through the old graph.

## Uniform construction

Take old coordinates A(v,a,x) for every first bit and input, with the equations just given. Add Boolean coordinates at v indexed by a, q and a pair of arbitrary tables (P,Q) from D to D. They assert that **one** legal suffix starting at the current emitted vertex has first and last output tables dominating P and Q pointwise. Use the following positive rules. The safety test at v is required in both.

* At e allow P ≤ E and Q ≤ E. No continuation is allowed.
* Else choose one next bit b and one reverse predecessor p with δ(p,b)=q. Require a true coordinate (a,p,P',Q') at v.K_b. Require Q ≤ Q' and, simultaneously for every x, P(x) at most the interior rule above with y=P'(x).

For the first emission use one auxiliary coordinate at F(e) for each a and old end state. It chooses a predecessor q on a and reads the corresponding coordinate at K_a. Check whether Q(P iterated |D| times from bottom) belongs to U. Take either first bit at the old endpoint. All current-vertex A values used by the rules can be replaced by their local right-hand sides, so the test needs only successor values. The old equations do not depend on the new coordinates. Solve them first and then take the least remaining solution. This equals the simultaneous least solution by monotonicity and comparison to any pre-fixed assignment. All new rules are monotone in successor data. In particular the indices P and Q used in the final test are fixed finite guesses, never arguments that grow with the solution.

With A fixed, the least Boolean solution is exactly finite successful derivations. Induction on derivations reconstructs one suffix whose actual tables dominate the two guesses. The induction uses monotonicity in the next value. Conversely backward induction over any legal finite suffix admits its exact tables. Thus no two inputs to the table can use different words, different origins or different predecessor choices. Even a nonmonotone guess P dominated by R gives iterates bounded by r, by induction using R(r)=r. Then Q at the final iterate is at most E(r). Exact guesses attain equality. This proves both implications. All indices and local rules depend only on T and I, so the construction can be iterated. No length bound on an extension, or on B, is needed.

## From tests to the terminal decision

For Finish, store at each non-end vertex and each state q the possibility of a safe finite completion starting at q. Allow immediate success at the original initial state. Otherwise follow K_b to a non-end vertex with an allowed predecessor p, exactly as in Section 8. To make destination tests local, store a second copy of the completion bit guarded by the destination safety checks. At e read the unguarded bit at F(e) for the end state. These positive equations express the finite walks by induction on their length in one direction and on the iteration number in the other. In particular the empty walk imposes no fresh safety check on the starting cursor.

Use the disjunction of zero through k−2 iterations of Pre on Finish. Products of the test domains implement disjunction. Lemma 5.2 and the existing one-letter reduction in Section 9 now give the same terminal answer, with the empty word checked separately. The split, periodic branch, arbitrary-tree interpretation, finite-tree consequence and explicit-top reduction are unchanged. This argument neither proves a smaller numerical witness bound nor predicts faster execution. Enumerating pairs of tables can be prohibitively expensive.

## Lean verification

The [uniform theorem](../lean/Subtail/FPEval.lean#L175) takes a test and the original instance. Its construction never receives the reference. Its proof quantifies over the actual coloured prefix graph of every safe reference and requires one whole labelled extension.

```lean
(pre I T).check (prefixGraph I B) = true ↔
  ∃ C, FirstReturnExt I B C ∧ T.check (prefixGraph I C) = true
```

The [local equations](../lean/Subtail/FPTest.lean) and [cut](../lean/Subtail/FPCut.lean) identify the least solution after restoring the entry. The [scanner](../lean/Subtail/FPScan.lean) and [suffix proof](../lean/Subtail/FPSuffix.lean) use lower bounds for both tables. [Evaluation](../lean/Subtail/FPEval.lean) proves the exact table identities and reconstructs the generator even from an arbitrary supplied extension. [Finish](../lean/Subtail/FPFinish.lean) checks the endpoint test against the original path semantics. The [terminal proof](../lean/Subtail/FPTerminal.lean) chooses a depth and uses the existing rank bound.

The [comparison theorems](../lean/Subtail/FPDecision.lean#L176) prove Boolean equality for every terminal instance, every bottom/product expression input and every explicit-top expression input. Both entailment theorems use the original semantics for arbitrary trees. The proofs of correctness come first and do not appeal to these equalities. The finite-tree decision and the original numerical bounds remain available via the published route.

### Dependency comparison

[Checked revision](https://github.com/mhenglein/TLCA-16-subtype-entailment/commit/be99f159f0be4652e37807b0f6d0b0974002c80a). The [audit](../experiments/fp_compare.lean) follows types and bodies recursively, counting distinct declarations rooted at `Subtail`, including generated declarations. The numbers measure neither the number of handwritten lemmas nor elapsed time.

| Correctness proof | Published | Fixed point | Fewer |
|---|---:|---:|---:|
| Terminal witness under terminal finals | 2,068 | 1,014 | 51.0% |
| Arbitrary trees, bottom and product | 2,931 | 1,895 | 35.3% |
| Arbitrary labelled trees, explicit top included | 3,214 | 2,167 | 32.6% |

The local preimage results have different statements. The published general query closure reaches 1,729 declarations. The endpoint lemma reaches 672. The proof on the right retains 67 declarations in RankQueryCoverage, 96 in RankQuerySound and four in RankQueryCompiler, including the trace representation, surgery and colour maps. The audit rejects dependencies on the old diagram compiler, closure theorems and terminal or entailment procedures. The broad file imports remain. A clean build therefore compiles both routes. No old proof files or default imports were changed.

### Verification commands

Use the repository's Lean 4.33.1 toolchain. From the repository root run

```sh
cd lean
lake build +Subtail.FPDecision
lake env leanchecker Subtail.FPDecision
lake env lean ../experiments/fp_compare.lean
lake env lean --run ../experiments/fp_cases.lean
lake env lean ../experiments/fp_terminal.lean
lake env lean Examples16.lean
lake env lean ../experiments/fp_examples.lean
```

A fresh checkout passed the 59-job build, kernel replay and the declaration audit. Both executable entailment definitions depend on `propext` and `Quot.sound`. The correctness theorems additionally use `Classical.choice`. The original and alternative passed the same ten expression examples. These can terminate through shortcuts. Two terminal controls and four tests of the finishing walk check the zero-depth case, a safe step, a bad state, an unwanted return and a forbidden flag. The seven direct scanner cases exercise actual preimages on Boolean tests, including one- and two-letter returns, a self-loop without a base case, a failure edge and a blocked state.

### Cost and scope

The proof defines a finite algorithm, but the tables can be enormous. For a three-state instance Finish has seven Boolean coordinates, hence 128 possible values. A single preimage permits 128^256 pairs of tables, before assigning anything to vertices. The algorithm stops at a stable assignment and checks each proposed bound before following the next scan bit. It still enumerates candidate tables. The direct tests do not demonstrate practical evaluation of a promoted three-state Finish test. There is no speedup claim. The next practical question is whether one can retain only maximal reachable table pairs, with a proof that pruning preserves the common extension.
