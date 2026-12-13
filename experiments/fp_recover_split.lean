import Subtail.FPRecoverEval

/-! Two legal suffixes of 010 agree or are strictly ordered at input 0.
Only the hidden identity response can pass at input 2. -/
namespace Subtail.FP.SplitTest
open RankQuery Recover

def I : Instance 5 where
  initial := 4
  transitions := #v[(none,none),(some 0,none),(none,some 1),(some 2,none),(some 2,none)]
  bad := Vector.replicate 5 false
  final := #v[true,false,false,false,false]
  flags := Vector.replicate 5 (Vector.replicate 5 false)

def B := oneLetter (k := 5) false 0 1

instance : Dom (Fin 3) where
  le := (· ≤ ·)
  dec := fun a b => inferInstanceAs (Decidable (a ≤ b))
  refl := Fin.le_refl
  trans := Fin.le_trans
  anti := Fin.le_antisymm
  bot := 0
  low := Fin.zero_le

def test (constant : Fin 3) : Test 5 (Fin 3) where
  rule := fun c r => if c.isEnd then
    if c.state == 3 then r (.K true) else constant
    else 2
  mono := by
    intro c u v h
    split
    · split
      · exact h _
      · exact Dom.refl _
    · exact Dom.refl _
  ok := fun x => decide (2 ≤ x.val)
  up := fun {_ _} h g => decide_eq_true (Nat.le_trans (of_decide_eq_true g) h)

def audit (constant : Fin 3) : IO Unit := do
  let T := test constant
  unless RankQueryDecision.safeReferenceCheck I B do throw (IO.userError "unsafe reference")
  let g : Cache I T B true [] := ⟨model I T B true [],rfl⟩
  let first := add I T B true [] 0 g
  let next := add I T B true [0] 2 first
  let old := entries I B true [0] first.val
  let raw := entries I B true [2,0] next.val
  let oldView := fetch I T B true [0] first
  let newView := fetch I T B true [2,0] next
  let before := old.map fun t => t 0
  let after := raw.map fun t => (t 1,t 0)
  let survivors := newView.map fun t => (t 1,t 0)
  let winner : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) := ((2,0),(2,2))
  let other := ((2,constant),(2,constant))
  unless before.length == (if constant == 0 then 1 else 2) &&
      oldView.map (fun t => t 0) == [(2,constant)] do
    throw (IO.userError "wrong original class or winner")
  unless after.length == 2 && after.contains winner && after.contains other &&
      survivors.contains winner && survivors.length == (if constant == 0 then 1 else 2) do
    throw (IO.userError "wrong recovered classes")
  let run := Recover.leaf I T B true
  unless run.2 == [2,0] && run.1.any T.ok && Recover.check I T B 1 && Nest.check I T B 1 do
    throw (IO.userError "failed orbit or disagreement")
  IO.println s!"constant={constant} old={before} recovered={after} retained={survivors} accept=true"

-- Only fresh endpoints have isEnd. Force both columns of every surviving
-- table to catch implementations that replay the old endpoint rule.
def traced : Test 5 (Fin 3) where
  rule c r := if c.isEnd then
      dbgTrace s!"stop {c.state} input {r (.K true)}" fun _ => (test 1).rule c r
    else (test 1).rule c r
  mono := by
    intro c u v h
    split <;> exact (test 1).mono c h
  ok := (test 1).ok
  up := (test 1).up

def traceRows : IO Unit := do
  let g : Cache I traced B true [] := ⟨model I traced B true [],rfl⟩
  let first := add I traced B true [] 0 g
  IO.println ((entries I B true [0] first.val).map fun t => t 0)
  let next := add I traced B true [0] 2 first
  IO.println ((entries I B true [2,0] next.val).map fun t => (t 1,t 0))

end Subtail.FP.SplitTest

open Subtail.FP.SplitTest in
def main (args : List String) : IO Unit := do
  if args == ["trace"] then return ← traceRows
  audit 0
  audit 1
