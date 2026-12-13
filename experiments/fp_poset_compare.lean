import Subtail.FPPosetEval
import Subtail.FPOverlapChain
import Subtail.FPLiveSize
import Lean

/-! Count transitive project declarations as in fp_compare.lean. -/
open Lean
private partial def visit (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: ns =>
    if seen.contains n then visit env ns seen else
    match env.find? n with
    | none => visit env ns seen
    | some ci =>
      let deps := (ci.value? (allowOpaque := true)).toList ++ [ci.type]
      visit env (deps.foldl (fun l e => e.getUsedConstants.toList ++ l) ns) (seen.insert n)

namespace Subtail.FP
open RankQuery RankQueryUnwind RankQueryFinishTrace
variable {k : Nat} (I : Instance k) (n : Nat) (B : Reference k) (hB : SafeReference I B)
include hB

theorem Overlap.finish_spec :
    Overlap.check I (finish I) B n (Overlap.finishPlan k) = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [Overlap.check_correct _ _ _ _ _ hB,finish_iff]

theorem Poset.finish_spec :
    Poset.check I (finish I) B n (Overlap.finishPlan k) = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [Poset.check_correct _ _ _ _ _ hB,finish_iff]

end Subtail.FP
open Subtail.FP

run_cmd do
  let env ← getEnv
  for n in [``Overlap.select_cover, ``Poset.select_cover, ``Overlap.uniform, ``Poset.uniform,
            ``Overlap.leaf_spec, ``Poset.leaf_spec, ``Overlap.check_correct, ``Poset.check_correct,
            ``Overlap.finish_spec, ``Poset.finish_spec, ``Poset.same_overlap, ``Poset.decideOn_iff,
            ``Poset.compare_iff, ``Poset.antichain, ``Poset.maximal] do
    let all := visit env [n]
    if all.contains ``sorryAx then throwError "Placeholder in {n}"
    logInfo m!"{n} {(all.toList.filter fun c => c.getRoot == `Subtail).length}"
  let proof := visit env [``Poset.finish_spec]
  for n in [``Overlap.check_correct, ``Overlap.leaf_spec, ``Live.check_correct,
            ``Trim.check_correct, ``Recover.check_correct, ``depth_correct] do
    if proof.contains n then throwError "Unexpected dependency {n}"
  for root in [``Poset.check, ``Overlap.finishPlan, ``Poset.decideOn] do
    let runtime := visit env [root]
    for n in [``Classical.choice, ``sorryAx, ``Overlap.check, ``Overlap.select, ``Live.check,
              ``Live.select, ``Trim.check, ``Trim.model, ``Recover.check, ``Recover.model,
              ``Max.solve, ``Live.savings] do
      if runtime.contains n then throwError "Unexpected executable dependency {n}"
  let update := visit env [``Recover.refineGraph]
  for n in [``Poset.select, ``Poset.build, ``Overlap.prepare, ``Live.select, ``Trim.forward,
            ``Recover.moves, ``Recover.arcs] do
    if update.contains n then throwError "Unexpected recomputation dependency {n}"

#print axioms Poset.decideOn_iff
#print axioms Poset.check
#print axioms Poset.select
#print axioms Poset.matches_iff
#print axioms Poset.antichain
#print axioms Poset.maximal
#print axioms Poset.uniform
#print axioms Poset.check_correct
#print axioms Poset.same_overlap
#print axioms Poset.finish_spec
