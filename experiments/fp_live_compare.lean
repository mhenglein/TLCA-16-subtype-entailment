import Subtail.FPLiveEval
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

theorem Trim.finish_spec :
    Trim.check I (finish I) B n = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [Trim.check_correct _ _ _ _ hB,finish_iff]

theorem Live.finish_spec :
    Live.check I (finish I) B n (Live.finishCap k) = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [Live.check_correct _ _ _ _ _ hB,finish_iff]

end Subtail.FP
open Subtail.FP

run_cmd do
  let env ← getEnv
  for n in [``Trim.leaf_spec, ``Live.leaf_spec, ``Trim.check_correct, ``Live.check_correct,
            ``Trim.finish_spec, ``Live.finish_spec, ``Live.savings, ``Live.uniform,
            ``Live.select_cover, ``Live.refine_eq, ``Live.absent_forever, ``Live.same_trim] do
    let all := visit env [n]
    if all.contains ``sorryAx then throwError "Placeholder in {n}"
    logInfo m!"{n} {(all.toList.filter fun c => c.getRoot == `Subtail).length}"
  let proof := visit env [``Live.finish_spec]
  for n in [``Trim.check_correct, ``Trim.leaf_spec, ``Recover.check_correct, ``depth_correct] do
    if proof.contains n then throwError "Unexpected dependency {n}"
  let runtime := visit env [``Live.check]
  for n in [``Classical.choice, ``Trim.check, ``Trim.model, ``Recover.check, ``Recover.model,
            ``Max.solve, ``Live.savings] do
    if runtime.contains n then throwError "Unexpected executable dependency {n}"
  -- Live.add wraps the unchanged update with an erased cache invariant.
  let update := visit env [``Recover.refineGraph]
  for n in [``Live.select, ``Trim.forward, ``Recover.moves, ``Recover.arcs] do
    if update.contains n then throwError "Unexpected recomputation dependency {n}"

#print axioms Live.check
#print axioms Live.select
#print axioms Live.uniform
#print axioms Live.refine_eq
#print axioms Live.absent_forever
#print axioms Live.savings
#print axioms Live.check_correct
#print axioms Live.same_trim
