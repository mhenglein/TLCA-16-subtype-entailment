import Subtail.FPDecision
import Lean

/-! Follow types and bodies, including generated declarations, as in the
December baseline. Report import-independent counts for both versions.
The equality proofs are separate and must not feed the new correctness proofs. -/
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
  let forbidden := [
    ``Subtail.RankQueryCoverage.closure_iff,
    ``Subtail.RankQuerySound.closure_reverse,
    ``Subtail.RankQueryCompiler.compileDiagram,
    ``Subtail.RankQueryEnumeration.preimage,
    ``Subtail.TerminalDecisionLazy.terminalWitnessCheckLazy,
    ``Subtail.RankQueryDecision.terminalWitnessCheck,
    ``Subtail.EntailmentDecision.entailsCheck,
    ``Subtail.EntailmentFast.entailsCheck,
    ``Subtail.ExplicitTopDecision.entailsCheck]
  for executable in [``Subtail.FP.Top.entailsCheck, ``Subtail.FP.ReferenceCheck.entailsCheck] do
    if (visit env [executable]).contains ``Classical.choice then
      throwError "{executable} depends on choice"
  for (old, fresh) in [
      (``Subtail.RankQueryCoverage.closure_iff, ``Subtail.FP.pre_correct),
      (``Subtail.RankQueryDecision.terminalWitnessCheck_correct, ``Subtail.FP.terminal_correct),
      (``Subtail.EntailmentDecision.entailsCheck_correct, ``Subtail.FP.ReferenceCheck.entailsCheck_correct),
      (``Subtail.TLCA16.entailsCheck_correct, ``Subtail.FP.Top.entailsCheck_correct)] do
    let a := visit env [old]
    let b := visit env [fresh]
    for n in forbidden do
      if b.contains n then throwError "{fresh} unexpectedly uses {n}"
    let left := a.toList.filter fun n => n.getRoot == `Subtail
    let right := b.toList.filter fun n => n.getRoot == `Subtail
    let shared := (left.filter fun n => b.contains n).length
    logInfo m!"{old} → {fresh}  {left.length} → {right.length}, shared {shared}"
    for p in [`Subtail.RankQueryCoverage, `Subtail.RankQuerySound, `Subtail.RankQueryCompiler] do
      let used := (right.filter fun n => p.isPrefixOf n).length
      logInfo m!"  retained {p} {used}"

#print axioms Subtail.FP.pre_correct
#print axioms Subtail.FP.terminal_correct
#print axioms Subtail.FP.ReferenceCheck.entailsCheck_correct
#print axioms Subtail.FP.Top.entailsCheck_correct
#print axioms Subtail.FP.same_terminal
#print axioms Subtail.FP.same_core
#print axioms Subtail.FP.same_top
#print axioms Subtail.FP.Top.entailsCheck
#print axioms Subtail.FP.ReferenceCheck.entailsCheck
