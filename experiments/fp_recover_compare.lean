import Subtail.FPRecoverEval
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

theorem Nest.finish_spec :
    Nest.check I (finish I) B n = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [Nest.check_correct _ _ _ _ hB,finish_iff]

theorem Recover.finish_spec :
    Recover.check I (finish I) B n = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [Recover.check_correct _ _ _ _ hB,finish_iff]

end Subtail.FP
open Subtail.FP

run_cmd do
  let env ← getEnv
  for n in [``Nest.leaf_spec, ``Recover.leaf_spec, ``Nest.check_correct, ``Recover.check_correct,
            ``Nest.finish_spec, ``Recover.finish_spec, ``Recover.refine_eq, ``Recover.split_class,
            ``Recover.same_nested] do
    let all := visit env [n]
    if all.contains ``sorryAx then throwError "Placeholder in {n}"
    logInfo m!"{n} {(all.toList.filter fun c => c.getRoot == `Subtail).length}"
  let proof := visit env [``Recover.finish_spec]
  for n in [``Nest.check_correct, ``Nest.leaf_spec, ``Sparse.check_correct, ``depth_correct] do
    if proof.contains n then throwError "Unexpected dependency {n}"
  for n in [``Recover.check, ``Recover.refineGraph] do
    if (visit env [n]).contains ``Classical.choice then throwError "Choice in {n}"
  if (visit env [``Recover.check]).contains ``Max.solve then throwError "Uses old saturation"
  let update := visit env [``Recover.refineGraph]
  for n in [``Recover.model, ``Recover.moves, ``Recover.arcs, ``Max.solve, ``Nest.fetchLeaf] do
    if update.contains n then throwError "Unexpected rebuild dependency {n}"

#print axioms Recover.check
#print axioms Recover.refineGraph
#print axioms Recover.refine_eq
#print axioms Recover.split_class
#print axioms Recover.check_correct
#print axioms Nest.check_correct
#print axioms Recover.same_nested
