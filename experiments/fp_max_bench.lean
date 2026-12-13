import Subtail.FPMaxEval
import Subtail.FPTerminal

/-! Timed checks use Lean's interpreter. Both reachable modes have the same
generation, caching and closure test. Only the deletion policy differs. -/
namespace Subtail.FP.Bench
open RankQuery

inductive Mode | original | duplicates | maximal deriving Repr

variable {k : Nat} {D : Type} [Dom D] [EnumF D]

@[noinline] def run (m : Mode) (I : Instance k) (T : Test k D) (B : Reference k) : Bool :=
  match m with
  | .original => (pre I T).check (prefixGraph I B)
  | .duplicates => Max.check I T B false
  | .maximal => Max.check I T B true

def sample (name : String) (m : Mode) (n : Nat) (I : Instance k) (T : Test k D)
    (B : Reference k) (expected : Bool) : IO Unit := do
  unless RankQueryDecision.safeReferenceCheck I B do throw (IO.userError "unsafe input")
  let t ← IO.monoNanosNow
  for _ in [:n] do
    unless run m I T B == expected do throw (IO.userError s!"failed: {name} {repr m}")
  let elapsed := (← IO.monoNanosNow) - t
  IO.println s!"{name} {repr m} {n} {elapsed / n} ns/check"
  (← IO.getStdout).flush
def chain (k : Nat) (start : Fin k) (digits : Fin k → Bool) : Instance k where
  initial := start
  transitions := Vector.ofFn fun i =>
    let p := if h : 0 < i.val then some (⟨i.val - 1, by omega⟩ : Fin k) else none
    if digits i then (none,p) else (p,none)
  bad := Vector.replicate k false
  final := Vector.ofFn fun i => decide (i.val = 0)
  flags := Vector.replicate k (Vector.replicate k false)

def overlap := chain 3 2 (fun _ => false)
def longer := chain 4 3 (fun i => i == 2)
def blocked := {overlap with bad := #v[false,false,true]}
def B := oneLetter (k := 3) false 0 1
def C := oneLetter (k := 4) false 0 1

def initial (I : Instance k) : Test k Bool where
  rule := fun c _ => c.state == I.initial
  mono := fun _ {_ _} _ => Dom.refl _
  ok := id
  up := fun {_ _} h => h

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

def small (m : Mode) (n : Nat) : IO Unit := do
  sample "overlap" m n overlap (initial overlap) B true
  sample "cycle" m n overlap (cycleOnly 3) B false
  sample "failure" m n overlap (back 3) B true
  sample "longer" m n longer (initial longer) C true
  sample "longcycle" m n longer (cycleOnly 4) C false
  sample "blocked" m n blocked (initial blocked) B false

/-- At the last bit of 010, each state from 3 onwards is a possible predecessor.
The test reads the last state and accepts only the greatest one. -/
def fork (n : Nat) : Instance (n+4) where
  initial := ⟨n+3, by omega⟩
  transitions := Vector.ofFn fun i =>
    match i.val with
    | 0 => (none,none)
    | 1 => (some ⟨0,by omega⟩,none)
    | 2 => (none,some ⟨1,by omega⟩)
    | _ => (some ⟨2,by omega⟩,none)
  bad := Vector.replicate _ false
  final := Vector.ofFn fun i => decide (i.val = 0)
  flags := Vector.replicate _ (Vector.replicate _ false)

def ref (n : Nat) := oneLetter (k := n+4) false ⟨0,by omega⟩ ⟨1,by omega⟩

instance (n : Nat) : Dom (Fin (n+1)) where
  le := (· ≤ ·)
  dec := fun a b => inferInstanceAs (Decidable (a ≤ b))
  refl := Fin.le_refl
  trans := Fin.le_trans
  anti := Fin.le_antisymm
  bot := 0
  low := Fin.zero_le

def lastState (n : Nat) : Test (n+4) (Fin (n+4)) where
  rule := fun c r => if c.isEnd then c.state else r .S
  mono := by intro c x y h; split; exact Dom.refl _; exact h _
  ok := fun q => decide ((fork n).initial ≤ q)
  up := fun {_ _} h g => decide_eq_true (Fin.le_trans (of_decide_eq_true g) h)

def count (n : Nat) (prune : Bool) :=
  let s := Max.lists (fork n) (lastState n) (ref n) prune
  (s (⟨0,by simp [ref,oneLetter]⟩,true,⟨2,by omega⟩)).length

def checkTraps : IO Unit := do
  let win := wins (initial overlap)
  let lo := fun _ : Bool => false
  let hi := fun _ : Bool => true
  unless !win (hi,lo) && !win (lo,id) && win (hi,id) do throw (IO.userError "mixed pairs")
  unless win (lo,Bool.not) && !win (hi,Bool.not) do throw (IO.userError "nonmonotone")
  unless (Max.thin true ([(hi,lo),(lo,id),(lo,lo),(hi,lo)] : List (PairT Bool))).length == 2 do
    throw (IO.userError "incomparable survivors")

end Subtail.FP.Bench
open Subtail.FP Subtail.FP.Bench

def main (args : List String) : IO Unit := do
  checkTraps
  let rounds := (args[1]?.bind String.toNat?).getD 1
  for j in [:rounds] do
    if args.head? == some "original" then
      small .original 1
    else
      let modes : List Mode := [.duplicates,.maximal]
      for m in (if j % 2 == 0 then modes else modes.reverse) do
        small m 10
        sample "finish" m 1 overlap (finish overlap) B true
        for n in [1,4,8] do
          sample s!"fork{n+4}" m 1 (fork n) (lastState n) (ref n) true
          let size := count n (match m with | .maximal => true | _ => false)
          IO.println s!"fork{n+4} retained {size}"
          unless size == (match m with | .maximal => 1 | _ => n+1) do
            throw (IO.userError "unexpected survivor count")
