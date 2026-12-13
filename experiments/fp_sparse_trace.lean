import Subtail.FPSparseCheck
import Subtail.FPTerminal

/-! A runtime guard for erased measures. The control must emit ENUMERATED.
The sparse evaluator should print true without calling this generator. -/
open Subtail Subtail.FP Subtail.RankQuery
@[instance_reducible] def traced : EnumF Bool where
  generate _ := dbgTrace "ENUMERATED" fun _ => [false,true]
  mem := by intro b; cases b <;> simp [dbgTrace]
  decEq := inferInstance

def I : Instance 3 where
  initial := 2
  transitions := #v[(none,none),(some 0,none),(some 1,none)]
  bad := Vector.replicate 3 false
  final := #v[true,false,false]
  flags := Vector.replicate 3 (Vector.replicate 3 false)

def t : Test 3 Bool where
  rule := fun c _ => c.state == I.initial
  mono := fun _ {_ _} _ => Dom.refl _
  ok := id
  up := fun {_ _} h => h

def main (args : List String) : IO Unit := do
  letI := traced
  if args == ["control"] then IO.println (EnumF.all (D := Bool)).length
  else IO.println (Sparse.check I t (oneLetter false 0 1))
