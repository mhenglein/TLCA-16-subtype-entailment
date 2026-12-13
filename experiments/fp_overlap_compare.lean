import Subtail.FPOverlapEval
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

theorem Live.finish_spec :
    Live.check I (finish I) B n (Live.finishCap k) = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [Live.check_correct _ _ _ _ _ hB,finish_iff]

end Subtail.FP
open Subtail.FP

run_cmd do
  let env ← getEnv
  for n in [``Live.select_cover, ``Overlap.select_cover, ``Live.uniform, ``Overlap.uniform,
            ``Live.leaf_spec, ``Overlap.leaf_spec, ``Live.check_correct, ``Overlap.check_correct,
            ``Live.finish_spec, ``Overlap.finish_spec, ``Overlap.same_live, ``Overlap.sound,
            ``Overlap.prepare_eq, ``Overlap.chain_iff, ``Overlap.compare_chain_iff] do
    let all := visit env [n]
    if all.contains ``sorryAx then throwError "Placeholder in {n}"
    logInfo m!"{n} {(all.toList.filter fun c => c.getRoot == `Subtail).length}"
  let proof := visit env [``Overlap.finish_spec]
  for n in [``Live.check_correct, ``Live.leaf_spec, ``Trim.check_correct, ``Trim.leaf_spec,
            ``Recover.check_correct, ``depth_correct] do
    if proof.contains n then throwError "Unexpected dependency {n}"
  for root in [``Overlap.check, ``Overlap.finishPlan, ``Overlap.chainPlan] do
    let runtime := visit env [root]
    for n in [``Classical.choice, ``sorryAx, ``Live.check, ``Live.select, ``Trim.check,
              ``Trim.model, ``Recover.check, ``Recover.model, ``Max.solve, ``Live.savings] do
      if runtime.contains n then throwError "Unexpected executable dependency {n}"
  let update := visit env [``Recover.refineGraph]
  for n in [``Overlap.select, ``Overlap.prepare, ``Live.select, ``Trim.forward, ``Recover.moves, ``Recover.arcs] do
    if update.contains n then throwError "Unexpected recomputation dependency {n}"

#print axioms Overlap.check
#print axioms Overlap.select
#print axioms Overlap.chainPlan
#print axioms Overlap.sound
#print axioms Overlap.compare_chain_iff
#print axioms Overlap.uniform
#print axioms Overlap.check_correct
#print axioms Overlap.same_live
#print axioms Overlap.finish_spec
