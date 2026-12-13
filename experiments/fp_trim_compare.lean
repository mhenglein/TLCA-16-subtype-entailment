import Subtail.FPTrimBound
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

theorem Recover.finish_spec :
    Recover.check I (finish I) B n = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [Recover.check_correct _ _ _ _ hB,finish_iff]

theorem Trim.finish_spec :
    Trim.check I (finish I) B n = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [Trim.check_correct _ _ _ _ hB,finish_iff]

end Subtail.FP
open Subtail.FP

run_cmd do
  let env ← getEnv
  for n in [``Recover.leaf_spec, ``Trim.leaf_spec, ``Recover.check_correct, ``Trim.check_correct,
            ``Recover.finish_spec, ``Trim.finish_spec, ``Trim.refine_eq, ``Trim.cache_bound,
            ``Trim.same_recovery] do
    let all := visit env [n]
    if all.contains ``sorryAx then throwError "Placeholder in {n}"
    logInfo m!"{n} {(all.toList.filter fun c => c.getRoot == `Subtail).length}"
  let proof := visit env [``Trim.finish_spec]
  for n in [``Recover.check_correct, ``Recover.leaf_spec, ``Sparse.check_correct, ``depth_correct] do
    if proof.contains n then throwError "Unexpected dependency {n}"
  for n in [``Trim.check, ``Recover.refineGraph] do
    if (visit env [n]).contains ``Classical.choice then throwError "Choice in {n}"
  if (visit env [``Trim.check]).contains ``Max.solve then throwError "Uses old saturation"
  let runtime := visit env [``Trim.check]
  for n in [``Recover.model, ``Recover.check, ``Trim.cache_bound] do
    if runtime.contains n then throwError "Unexpected executable dependency {n}"
  let update := visit env [``Recover.refineGraph]
  for n in [``Trim.model, ``Trim.forward, ``Recover.moves, ``Recover.arcs, ``Max.solve, ``Nest.fetchLeaf] do
    if update.contains n then throwError "Unexpected rebuild dependency {n}"

#print axioms Trim.check
#print axioms Recover.refineGraph
#print axioms Trim.refine_eq
#print axioms Trim.cache_bound
#print axioms Trim.exact_nodes
#print axioms Trim.check_correct
#print axioms Recover.check_correct
#print axioms Trim.same_recovery
