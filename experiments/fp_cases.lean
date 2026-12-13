import Subtail.FPEval

/-! Direct evaluations of the scanner, with no call to the original solver.
The only extension of the first base is 00. In the second it is 010. -/
namespace Subtail.FP.Cases
open RankQuery

def chain (k : Nat) (start : Fin k) (digits : Fin k → Bool) : Instance k where
  initial := start
  transitions := Vector.ofFn fun i =>
    let pred := if h : 0 < i.val then some (⟨i.val - 1, by omega⟩ : Fin k) else none
    if digits i then (none,pred) else (pred,none)
  bad := Vector.replicate k false
  final := Vector.ofFn fun i => decide (i.val = 0)
  flags := Vector.replicate k (Vector.replicate k false)

def overlap := chain 3 2 (fun _ => false)
def longer := chain 4 3 (fun i => i == 2)
def B : Reference 3 := ⟨[false],fun i => if i == 0 then 0 else 1⟩
def C : Reference 4 := ⟨[false],fun i => if i == 0 then 0 else 1⟩

def initial (I : Instance k) : Test k Bool where
  rule := fun c _ => c.state == I.initial
  mono := fun _ {_ _} _ => Dom.refl _
  ok := id
  up := fun {_ _} h => h

/-- On 00 the last vertex has a K₀ self-loop. It cannot justify itself. -/
def cycleOnly (k : Nat) : Test k Bool where
  rule := fun _ r => r (.K false)
  mono := fun _ {_ _} h => h _
  ok := id
  up := fun {_ _} h => h

def back (k : Nat) : Test k Bool where
  rule := fun c r => decide (c.state.val = 1) || r .F
  mono := by
    intro c u v h
    change _ = true → _ = true
    simp only [Bool.or_eq_true]
    exact Or.imp id (h _)
  ok := id
  up := fun {_ _} h => h

def blocked := {overlap with bad := Vector.ofFn fun i => i == 2}

end Subtail.FP.Cases
open Subtail Subtail.FP Subtail.FP.Cases Subtail.RankQuery
private def verify (label : String) (test : Unit → Bool) : IO Unit := do
  unless test () do throw (IO.userError label)
  IO.println s!"PASS  {label}"

def main : IO Unit := do
  verify "base has not reached the initial state" fun _ =>
    !(initial overlap).check (prefixGraph overlap B)
  verify "one-letter overlapping return" fun _ =>
    (pre overlap (initial overlap)).check (prefixGraph overlap B)
  verify "self-loop without a base case" fun _ =>
    !(pre overlap (cycleOnly 3)).check (prefixGraph overlap B)
  verify "failure edge to old endpoint" fun _ =>
    (pre overlap (back 3)).check (prefixGraph overlap B)
  verify "two-letter return" fun _ =>
    (pre longer (initial longer)).check (prefixGraph longer C)
  verify "longer return without a base case" fun _ =>
    !(pre longer (cycleOnly 4)).check (prefixGraph longer C)
  verify "blocked fresh state" fun _ =>
    !(pre blocked (initial blocked)).check (prefixGraph blocked B)
