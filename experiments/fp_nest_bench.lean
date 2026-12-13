import Subtail.FPNestEval

/-! Depth two. Compare the old sparse outer call on a dense preimage
with two sparse layers. Time only the checks, separately count rows. -/
namespace Subtail.FP.NestBench
open RankQuery
variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Nest.Code D]

def loop : Instance 1 where
  initial := 0
  transitions := #v[(some 0,none)]
  bad := #v[false]
  final := #v[true]
  flags := #v[#v[false]]

def B := oneLetter (k := 1) false 0 0
def C := oneLetter (k := 4) false 0 1

def chain (block : Bool) : Instance 4 where
  initial := 3
  transitions := #v[(none,none),(some 0,none),(some 1,none),(some 2,none)]
  bad := #v[false,false,false,block]
  final := #v[true,false,false,false]
  flags := Vector.replicate 4 (Vector.replicate 4 false)

instance : Dom (Fin 1) where
  le := (· ≤ ·)
  dec := fun a b => inferInstanceAs (Decidable (a ≤ b))
  refl := Fin.le_refl
  trans := Fin.le_trans
  anti := Fin.le_antisymm
  bot := 0
  low := Fin.zero_le

def single : Test 1 (Fin 1) where
  rule := fun _ _ => 0
  mono := fun _ {_ _} _ => Dom.refl _
  ok := fun _ => true
  up := fun {_ _} _ => id

def test (base : Bool) : Test 1 Bool where
  rule := fun _ r => if base then true else r (.K false)
  mono := by intro c x y h; split; exact Dom.refl _; exact h _
  ok := id
  up := fun {_ _} h => h

@[noinline] def evaluate (both : Bool) (I : Instance k) (T : Test k D) (R : Reference k) :=
  if both then Nest.check I T R 2 else Sparse.check I (pre I T) R

def sample (modes : List Bool) (round : Nat) (name : String) (I : Instance k)
    (T : Test k D) (R : Reference k) (expected : Bool) : IO Unit := do
  unless RankQueryDecision.safeReferenceCheck I R do throw (IO.userError "unsafe input")
  for both in (if round % 2 == 1 then modes else modes.reverse) do
    let t ← IO.monoNanosNow
    unless evaluate both I T R == expected do throw (IO.userError s!"failed {name} {both}")
    let elapsed := (← IO.monoNanosNow) - t
    let mode := if both then "nested" else "sparse-pre"
    IO.println s!"{round},{name},{mode},{expected},{elapsed}"
    (← IO.getStdout).flush

def rows (name : String) (I : Instance k) (T : Test k D) (R : Reference k) : IO Unit := do
  for a in [false,true] do
    let s := (Nest.outer I T a (Nest.levels I R 1)).2
    let u := Nest.lift I T a s
    let left := (Nest.leaf I u R false).2.length
    let right := (Nest.leaf I u R true).2.length
    IO.println s!"{name},{a},{s.length},{left},{right}"

-- Trace the generator for the response domain only. Enumerating the
-- bits of the alphabet is a separate operation.
@[instance_reducible] def traced : EnumF Bool where
  generate _ := dbgTrace "ENUMERATED" fun _ => [false,true]
  mem := by intro b; cases b <;> simp [dbgTrace]
  decEq := inferInstance

end Subtail.FP.NestBench

open Subtail.FP Subtail.FP.NestBench in
def main (args : List String) : IO Unit := do
  let task := args.headD "all"
  let modes := if args.contains "new" then [true] else [true,false]
  if task == "trace" || task == "control" then
    letI := traced
    if task == "control" then IO.println (EnumF.all (D := Bool)).length
    else IO.println (Nest.check loop (test true) B ((args[1]?.bind String.toNat?).getD 2))
    return
  if task == "rows" then
    IO.println "case,outer_bit,outer_rows,inner_false,inner_true"
    rows "positive" loop (test true) B
    rows "cycle" loop (test false) B
    rows "finish" loop (finish loop) B
    rows "chain" (chain false) (finish (chain false)) C
    return
  IO.println "round,case,mode,result,ns"
  for i in [:((args[1]?.bind String.toNat?).getD 1)] do
    let r := i+1
    if task == "all" || task == "single" then sample modes r "single" loop single B true
    if task == "all" || task == "bool" then
      sample modes r "positive" loop (test true) B true
      sample modes r "cycle" loop (test false) B false
    if task == "all" || task == "finish" then sample [true] r "finish" loop (finish loop) B true
    if task == "all" || task == "chain" then
      for block in [false,true] do
        let I := chain block
        sample [true] r (if block then "blocked" else "chain") I (finish I) C (!block)
