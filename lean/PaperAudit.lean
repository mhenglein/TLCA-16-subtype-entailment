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

section
open Section12

-- The guard compiler uses subterm spellings, including repeated products.
#guard (show Bool from Id.run do
  let x := ident (List.replicate 80 true)
  let y := ident []
  let p := x ++ y ++ [.prod]
  let w := p ++ p ++ [.ask]
  let guard := fun (a : Tape) => [Sym.le] ++ a ++ [.delim,.delim]
  let part := guard x ++ guard y ++ guard p ++ [.eqn] ++ p ++ [.delim] ++
    x ++ [.delim] ++ y ++ [.delim]
  let out := part ++ part ++ [.eqn,.delim,.delim,.delim,.ask] ++ p ++ [.delim] ++ p ++ [.delim]
  return Section12.Syntax.sanitize w == w && scan Upper.rules [] w == ([], out) &&
    unbinary (binary out) == out)

#guard (show Bool from Id.run do
  let x := ident []
  let invalid : List Tape := [[], [.start,.bit false], x ++ [.bot,.ask],
    x ++ x ++ x ++ [.ask], x ++ [.prod,.ask], x ++ x ++ [.le], x ++ x ++ [.ask,.stop]]
  return invalid.all fun w => !(Section12.Syntax.valid .terms [] w))

-- Three loops, including a silent one. Split the 1-edge inside its destination.
#guard (show Bool from Id.run do
  let b := ident []
  let z := ident [false]
  let src := ident [true]
  let ref := b ++ b ++ [.prod,.bot,.prod] ++ b ++ [.le]
  let query := src ++ b ++ [.ask]
  let edge := fun (s : Option Bool) => b ++ [.mark s] ++ b ++ [.done]
  let input := [Sym.header] ++ edge none ++ edge (some false) ++ b ++ [.mark (some true),.start]
  let (q, part) := Lower.filter.feed none input
  let (_, rest) := Lower.filter.feed q [.stop,.done,.initial,.start,.stop,.ask]
  let finish : Tape := [.prod,.bot,.prod,.le]
  let expected := ref ++ src ++ src ++ [.le] ++ src ++ src ++ z ++ finish ++
    src ++ z ++ src ++ finish ++ query
  return part ++ rest == expected &&
    (Lower.filter.feed none [.header,.initial,.start,.stop,.ask]).2 == ref ++ query)
end

-- All modules must come through Subtail, including the terminal bound and
-- the producer. Check generated helpers as well as the named declarations.
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := [`Subtail.PaperTrees, `Subtail.PaperGuards, `Subtail.PaperPaths,
    `Subtail.PaperModels, `Subtail.PaperAutomata, `Subtail.RankQueryLengthBound,
    `Subtail.RegularCountermodelProducer,
    `Subtail.Section12Machine, `Subtail.Section12Table, `Subtail.Section12Storage,
    `Subtail.Section12Stream, `Subtail.Section12Syntax, `Subtail.Section12Guard,
    `Subtail.Section12Flat, `Subtail.Section12Upper, `Subtail.Section12Hardness,
    `Subtail.Section12Words, `Subtail.Section12Grammar, `Subtail.Section12Language,
    `Subtail.Section12]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    for n in names do
      for ax in (← collectAxioms n) do
        unless [`propext, `Quot.sound, `Classical.choice].contains ax do
          throwError "Unexpected axiom {ax} in {n}"
    IO.println s!"Audited {names.size} declarations in {m}"
  -- Audit the actual word operations. Lower.translate is a semantic
  -- certificate containing a proof of regular satisfiability. The
  -- machine writes its code with Lower.filter (see Lower.feed_input).
  let executable := [`Subtail.EntailmentDecision.entailsCheck, `Subtail.EntailmentFast.entailsCheck,
    `Subtail.FiniteTreeDecision.entailsCheck, `Subtail.ExplicitTopDecision.entailsCheck,
    `Subtail.PaperTrees.ask, `Subtail.PaperTrees.questions, `Subtail.PaperTrees.combine,
    `Subtail.PaperModels.finiteSatCheck, `Subtail.PaperAutomata.premises,
    `Subtail.RankQueryLengthBound.witnessBound, `Subtail.Section12.binary,
    `Subtail.Section12.Syntax.sanitize, `Subtail.Section12.Syntax.validator,
    `Subtail.Section12.Upper.rules, `Subtail.Section12.Upper.translate, `Subtail.Section12.scan,
    `Subtail.Section12.scanner, `Subtail.Section12.fill, `Subtail.Section12.edit,
    `Subtail.Section12.Lower.input, `Subtail.Section12.Lower.filter,
    `Subtail.Section12.Filter.post, `Subtail.Section12.Filter.feed]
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
#print axioms Subtail.Section12.proposition_12_1
#print axioms Subtail.Section12.theorem_12_3
#print axioms Subtail.Section12.theorem_12_3_full
