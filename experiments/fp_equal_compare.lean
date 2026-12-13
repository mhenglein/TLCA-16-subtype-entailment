import Subtail.FPEqualEval
import Subtail.FPEqualLower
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

theorem Poset.finish_spec :
    Poset.check I (finish I) B n (Overlap.finishPlan k) = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [Poset.check_correct _ _ _ _ _ hB,finish_iff]

theorem Equal.finish_spec :
    Equal.check I (finish I) B (Equal.finishing I) (Overlap.finishPlan k) n = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [Equal.check_correct _ _ _ _ _ _ hB,finish_iff]

end Subtail.FP
open Subtail.FP

run_cmd do
  let env ← getEnv
  for n in [``Equal.every_point_visited, ``Equal.generates_iff, ``Equal.generates_finish,
            ``Equal.constant_upper, ``Equal.keyed, ``Equal.same_rule, ``Equal.finishing,
            ``Poset.matches_iff, ``Equal.matches_iff, ``Equal.select_eq, ``Equal.same_poset,
            ``Poset.uniform, ``Equal.uniform, ``Poset.check_correct, ``Equal.check_correct,
            ``Poset.finish_spec, ``Equal.finish_spec] do
    let all := visit env [n]
    if all.contains ``sorryAx then throwError "Placeholder in {n}"
    logInfo m!"{n} {(all.toList.filter fun c => c.getRoot == `Subtail).length}"
  let proof := visit env [``Equal.finish_spec]
  for n in [``Overlap.check_correct, ``Overlap.leaf_spec, ``Live.check_correct,
            ``Trim.check_correct, ``Recover.check_correct, ``depth_correct] do
    if proof.contains n then throwError "Unexpected dependency {n}"
  for root in [``Equal.check, ``Equal.keyed, ``Equal.finishing, ``Overlap.finishPlan] do
    let runtime := visit env [root]
    for n in [``Classical.choice, ``sorryAx, ``Overlap.check, ``Overlap.select, ``Live.check,
              ``Live.select, ``Trim.check, ``Trim.model, ``Recover.check, ``Recover.model,
              ``Max.solve, ``Live.savings] do
      if runtime.contains n then throwError "Unexpected executable dependency {n}"
  let finish := visit env [``Equal.finishing]
  for n in [``Poset.index, ``Poset.guide, ``Poset.select] do
    if finish.contains n then throwError "Unexpected fallback dependency {n}"

#print axioms Equal.every_point_visited
#print axioms Equal.generates_iff
#print axioms Equal.same_rule
#print axioms Equal.generates_finish
#print axioms Equal.constant_upper
#print axioms Equal.keyed
#print axioms Equal.finishing
#print axioms Equal.matches_iff
#print axioms Equal.select_eq
#print axioms Equal.uniform
#print axioms Equal.check
#print axioms Equal.check_correct
#print axioms Equal.same_poset
#print axioms Equal.finish_spec
