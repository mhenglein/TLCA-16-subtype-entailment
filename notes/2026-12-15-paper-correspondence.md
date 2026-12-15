# From actual nodes to the explicit-top decision

15 December 2026 · A010 / C088 · issue #82 · base `38a8102`

This records the comparison at issue 82. The [later Section 12 proofs](2026-12-15-section12.md)
supersede the encoding and complexity coverage below.

## Ordinary proof for §§14.1 and 14.4

Take a finite list of inequalities and one query on finite expressions with
variables, bottom, top and covariant product. A variable may denote any
partial tree. Represent its labelling by a relation on addresses and labels.
The root exists, each address has at most one label, and for each bit a child
exists exactly when the parent is a product. Thus every strict prefix of an
actual node is an actual product. No test for membership, bound on depth or
regularity assumption is needed.

At an address take its actual label if present, or the label of a leaf on
the path. One of these exists by induction on the address length. At the
next bit, either the previous observation was a product with an actual
child, or the path has already reached a leaf. Uniqueness follows because
two prefixes of one word are comparable, and a leaf has no strict
descendant. A leaf observation persists after any suffix. This gives a
total labelling. Conversely, keep the root and the children of every
product observation. Persistence ensures every product observation is
itself kept. Totalizing these nodes agrees everywhere with the original
labelling, by persistence. Pruning a totalized tree recovers its domain by
the child law and its labels by uniqueness. This includes the tree in
which every address is an actual product.

Define subtyping independently on partial trees by the greatest relation
respecting the bottom, top and two-child root rule. Totalization commutes
with leaves and product because the total labels agree at all actual nodes.
Every total tree with product root decomposes into its two branches.
Transport any relation satisfying the root rule along the bijection in
either direction. The transported relation satisfies the same rule, so
order is preserved and reflected. Pointwise comparison of the three labels
then gives inclusion of the non-bottom set P and the top set H, or inclusion
of P and reverse inclusion of the complement Q of H. The two bits distinguish
all three labels. For surjectivity use the checked covering-pair construction
`TLCA16.realize` and prune. A right ideal H contained in P gives exactly a
prefix-closed complement Q covering all addresses with P.

Expression induction gives commutation with evaluation. Transporting one
valuation for all inequalities at once gives equivalence of models and
entailment in both directions. The already checked `TLCA16.entailsCheck_correct`
then decides the partial-tree question, also with inconsistent premises.
List the two inconsistency questions and both projected comparisons as
four top-free inputs. Combining their answers by disjunction and conjunction
is definitionally the existing test. This bounds the number of queries
in the reduction, without a time bound for an individual query.

## Checks and scope

The critical tests are opposite leaves, a product containing a leaf whose
strict descendants are absent, and the infinite full product versus top.
The inverse and order claims are stronger than needed for one decision.
A failure of either would indicate a representation problem and would not
by itself establish undecidability.

## Guarding the constant-free reduction

For Proposition 12.1, use the existing naming of product occurrences and
assume the forest of premises and the query contains no bottom. Its
definitions are exactly pairs of opposite product inequalities. The added
name ω satisfies ω = ω × ω, so induction at every address gives the full
product tree. Below it the top set is empty. The positive observation is
then an order isomorphism onto bottom/product trees (realize with empty
top set), and it preserves products. Thus every naming valuation extends
to the guarded target and every guarded valuation restricts back, with
the query unchanged. This proves the semantic reduction. Polynomial
encoding size and the external complexity theorem are separate arguments.

## Binary automata in Theorem 12.3

Use the paper’s finite list of letter and epsilon edges, with every state
accepting. In an address, find the first 1 at an even position. If it
exists, the blocks 00 and 01 preceding it decode to a unique word u.
All additional bits after the violation are irrelevant. The set K has
no violation. Its reference inequality forces every address in K by
induction over blocks. In any model, a run on u followed by one more
letter forbids a violation after u. Each transition consumes a block,
an epsilon edge preserves the address and the final letter rule forbids
an initial 1. Universality thus implies entailment.

Conversely assign K to the reference and the full product to the spare
variable. At state i include every valid address and exactly those
violating addresses whose preceding word u is unreadable from i. The
first violation persists under extension, so these are trees. An edge
reading a block transfers unreadability to its destination on the suffix.
Thus all premises hold, even when the language is universal. A missing
word v separates at c(v)1. Apply Proposition 12.2 to transfer entailment
to the regular semantics. This argument verifies the semantic part only.
The logspace transducer, bit representation and source hardness theorem
are distinct complexity claims.

## Correspondence review

Andy Gordon's [report](https://github.com/AndrewDGordon/TLCA-16-subtype-entailment/blob/d6c32fbdb7baa51b05ad4a5af9cdad1e46731e4e/paper-imprimatur/REPORT.md)
and [table](https://github.com/AndrewDGordon/TLCA-16-subtype-entailment/blob/d6c32fbdb7baa51b05ad4a5af9cdad1e46731e4e/paper-imprimatur/CORRESPONDENCE.md)
identified differences between the manuscript and its formal statements.
This comparison uses the text of both documents, main at
[38a8102](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/38a8102789b6c96c3eff8ffad043e19ef027abf4)
and the [new proof](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/44cb48b70bb9668da80fba28cb64963de99d6a6c/lean/Subtail).
The [declaration map](../paper/lean-map.md) links each of the 30 results
to the checked files. It gives dependencies, not a claim that a single
declaration repeats every sentence or follows the same proof.

| Results | Readback |
|---|---|
| 1.1, 1.2 | The Booleans work uniformly for all finite expression inputs. A binary product-address set is bounded in depth iff it has a finite listing. At bounded depth, filter the finite set of short words. In the other direction take the maximum length plus one. |
| 2.1, 3.1 | Extension, restriction and correctness of the representatives give naming in both directions. The closure of the path seeds is least among models containing those seeds when the denials are safe. |
| 3.2, 3.3 | `Normal` splits both stacks over one common suffix and one intermediate control. It works for any stack system. The cut and witness lemmas give the equivalence, and the separation test decides the condition for a fixed word. |
| 4.1, 4.2 | Absorption holds on all physical states. Safe extension and terminalization give the split under absorption. |
| 5.1, 5.2 | The rank bound allows any start. The parent and first-return statements are separate. |
| 6.1 | The old first-hit equivalence was about words. For a safe reference, read the labels on the new positions as a trace. At each step, the reverse transition and the Bad test follow from safety. The new border test splits into the diagonal flag and the old mask at the failure cursor. Induction down the trace gives all the generator tests. Conversely the first hit and those tests give a safe extension. Arbitrary literal extensions are recovered up to unused labels beyond the word, with the same coloured graph. |
| 7.1, 8.1 | The preimage concerns one shared extension of the whole conjunction. It needs no numerical compiler estimate. The finishing equivalence starts at the initial state. |
| 9.1, 9.2 | Semantic unwinding holds for any query. The decision assumes terminal finals. |
| 10.1, 10.2, 10.3 | The monitor equivalence needs a positive period and safe seed, without finality or an empty column. `PrefixGood` alone tests suffixes. At the witness endpoint the existing `witness_safeRun` supplies the other half. `GoodPrefix` joins them. Extraction uses absorption and a nonempty safe cycle at a final state. The infinite decision retains absorption. |
| 11.1 | The explicit computable bound supplies the stated existence result. It need not equal the enumeration maximum, including its convention at zero states. |
| 12.1, 12.3 | The two semantic reductions above are checked. Encoding costs, source hardness and the cited PSPACE upper bound remain on paper. The automata reduction is for arbitrary and regular trees only. |
| 12.2 | A missed inequality gives a finite graph and a separating word. Every root unfolds to a regular tree. Thus a failure on arbitrary trees also fails on regular ones. The reverse implication for failures is by inclusion. The graph may have cycles. |
| 13.1, 13.2 | The base map already cited the no-loop and exact path-length lemmas. The existential bound alone was insufficient. The new direct theorem gives strict length below the control count. With seed lengths at most d, the common suffix has length at most d, hence the derived length is below n+d. A consuming return still forces infinite growth. |
| 13.3, 13.4 | Growth rules out every finite model. Without growth, the uniform bound gives entailment transfer. For satisfiability, take the closure of the forced roots. An arbitrary model makes the denials safe and the bound makes the closure finite. The converse follows by forgetting finiteness and excluding growth. The two equivalences and the normalized satisfiability test are now explicit. |
| 14.1, 14.4 | Both inverse identities, order, the two observation bijections, evaluation, models, universal validity and four questions are checked on the partial trees above. |
| 14.2, 14.3 | The forced-top and lifting results allow arbitrary name families. Lifting a projected model requires satisfiability of the other projection. The two inconsistency tests handle the remaining cases. |

The terminal bound and regular producer were absent from the default
import graph, although they had separate checks. Both are now default
imports. [PaperAudit](../lean/PaperAudit.lean) imports only the default
library and Lean. It checks all declarations of the five new modules and
these two imports, including generated declarations, for axioms outside
`propext`, `Quot.sound` and `Classical.choice`. It separately excludes
choice for ten named executable definitions. The graph producer has
proof dependencies on choice. No claim about it or external Python code
follows from those ten checks.
