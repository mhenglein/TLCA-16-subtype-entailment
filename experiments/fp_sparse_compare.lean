import Subtail.FPSparseCheck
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

run_cmd do
  let env ← getEnv
  let old := visit env [``Subtail.FP.Max.check_correct]
  let new := visit env [``Subtail.FP.Sparse.check_correct]
  let project := fun (s : NameSet) => s.toList.filter fun n => n.getRoot == `Subtail
  let shared := ((project old).filter fun n => new.contains n).length
  logInfo m!"Max.check_correct {(project old).length}, Sparse.check_correct {(project new).length}, shared {shared}"
  for n in [``Subtail.FP.Max.check, ``Subtail.FP.Max.output, ``Subtail.FP.Max.check_correct, ``Subtail.FP.pre, ``Subtail.FP.scan, ``sorryAx] do
    if new.contains n then throwError "Unexpected dependency {n}"
  if (visit env [``Subtail.FP.Sparse.check]).contains ``Classical.choice then
    throwError "Executable uses choice"

#print axioms Subtail.FP.Sparse.check
#print axioms Subtail.FP.Sparse.only_reachable
#print axioms Subtail.FP.Sparse.check_correct
#print axioms Subtail.FP.Sparse.same_max
