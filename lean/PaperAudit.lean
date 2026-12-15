import Lean
import Subtail

/-! Regression checks for the default build and paper statements. -/
open Subtail Lean

section
open PaperTrees

-- No actual nodes below a leaf, even though the path has an observation.
example (u : Word) : ¬ domain (leaf .top (by simp)) (true :: u) := by
  rintro ⟨_,h,_⟩
  cases h

example (u : Word) (t : PaperTrees.Tree) :
    (totalize (product (leaf .bot (by simp)) t)).label (false :: u) = .bot := by
  rw [totalize_product, totalize_leaf]
  rfl

-- Every node of the infinite full product exists. It is strictly below top.
example (w : Word) : PaperGuards.omegaTree.node w .prod :=
  (actual_product _ _).mp (by rw [PaperGuards.omegaTree,totalize_prune]; rfl)

example : ¬ Below (leaf .top (by simp)) PaperGuards.omegaTree := by
  rw [PaperGuards.guard_iff]
  exact fun h => h [] (by rw [H,totalize_leaf]; rfl)

end

-- All modules must come through Subtail, including the terminal bound and
-- the producer. Check generated helpers as well as the named declarations.
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := [`Subtail.PaperTrees, `Subtail.PaperGuards, `Subtail.PaperPaths,
    `Subtail.PaperModels, `Subtail.PaperAutomata, `Subtail.RankQueryLengthBound,
    `Subtail.RegularCountermodelProducer]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    for n in names do
      for ax in (← collectAxioms n) do
        unless [`propext, `Quot.sound, `Classical.choice].contains ax do
          throwError "Unexpected axiom {ax} in {n}"
    IO.println s!"Audited {names.size} declarations in {m}"
  let executable := [`Subtail.EntailmentDecision.entailsCheck, `Subtail.EntailmentFast.entailsCheck,
    `Subtail.FiniteTreeDecision.entailsCheck, `Subtail.ExplicitTopDecision.entailsCheck,
    `Subtail.PaperTrees.ask, `Subtail.PaperTrees.questions, `Subtail.PaperTrees.combine,
    `Subtail.PaperModels.finiteSatCheck, `Subtail.PaperAutomata.premises,
    `Subtail.RankQueryLengthBound.witnessBound]
  for n in executable do
    unless env.contains n do throwError "Missing entry point {n}"
    let axioms ← collectAxioms n
    for ax in axioms do
      unless [`propext, `Quot.sound].contains ax do
        throwError "Unexpected runtime dependency {ax} in {n}"
    IO.println s!"Executable {n} uses {axioms.toList}"

#print axioms Subtail.PaperTrees.entailsCheck_correct
#print axioms Subtail.PaperTrees.four_calls
#print axioms Subtail.RegularCountermodelProducer.produce
