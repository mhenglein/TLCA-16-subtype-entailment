import Subtail.FPTrimEval

/-! Native benchmark for exact-key trimming. Each invocation evaluates one
case in one fresh process. The timer brackets only the forced Boolean result.
-/
namespace Subtail.FP.TrimBench
open RankQuery
variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Nest.Code D]

@[noinline] def evaluate (trim : Bool) (I : Instance k) (T : Test k D)
    (B : Reference k) (n : Nat) : Bool :=
  if trim then Trim.check I T B n else Recover.check I T B n

def runTest (trim : Bool) (name : String) (I : Instance k) (T : Test k D)
    (B : Reference k) (n : Nat) (expected : Bool) : IO Unit := do
  unless RankQueryDecision.safeReferenceCheck I B do
    throw (IO.userError s!"unsafe reference in {name}")
  let started ← IO.monoNanosNow
  let result := evaluate trim I T B n
  unless result == expected do
    throw (IO.userError s!"wrong result in {name}")
  let elapsed := (← IO.monoNanosNow) - started
  let mode := if trim then "trim" else "baseline"
  IO.println s!"{name},{mode},{result},{elapsed}"
  (← IO.getStdout).flush

def chain (k : Nat) (start : Fin k) : Instance k where
  initial := start
  transitions := Vector.ofFn fun i =>
    let p := if h : 0 < i.val then some (⟨i.val - 1, by omega⟩ : Fin k) else none
    (p,none)
  bad := Vector.replicate k false
  final := Vector.ofFn fun i => decide (i.val = 0)
  flags := Vector.replicate k (Vector.replicate k false)

def overlap : Instance 3 := chain 3 2
def blocked : Instance 3 := {overlap with bad := #v[false,false,true]}
def B3 := oneLetter (k := 3) false 0 1

def initial (I : Instance k) : Test k Bool where
  rule := fun c _ => c.state == I.initial
  mono := fun _ {_ _} _ => Dom.refl _
  ok := id
  up := fun {_ _} h => h

def inc (x : Fin 8) : Fin 8 := ⟨min 7 (x.val + 1), by omega⟩

instance (n : Nat) : Dom (Fin (n+1)) where
  le := (· ≤ ·)
  dec := fun a b => inferInstanceAs (Decidable (a ≤ b))
  refl := Fin.le_refl
  trans := Fin.le_trans
  anti := Fin.le_antisymm
  bot := 0
  low := Fin.zero_le

def ramp : Test 3 (Fin 8) where
  rule := fun _ r => inc (r (.K false))
  mono := by
    intro c x y h
    have le : (x (.K false)).val ≤ (y (.K false)).val := h _
    change (inc (x (.K false))).val ≤ (inc (y (.K false))).val
    unfold inc
    simp only
    omega
  ok := fun x => decide (7 ≤ x.val)
  up := fun {_ _} h g => decide_eq_true (Nat.le_trans (of_decide_eq_true g) h)

def fork (n : Nat) : Instance (n + 4) where
  initial := ⟨n + 3, by omega⟩
  transitions := Vector.ofFn fun i =>
    match i.val with
    | 0 => (none,none)
    | 1 => (some ⟨0,by omega⟩,none)
    | 2 => (none,some ⟨1,by omega⟩)
    | _ => (some ⟨2,by omega⟩,none)
  bad := Vector.replicate _ false
  final := Vector.ofFn fun i => decide (i.val = 0)
  flags := Vector.replicate _ (Vector.replicate _ false)

def forkB (n : Nat) := oneLetter (k := n + 4) false ⟨0,by omega⟩ ⟨1,by omega⟩

def lastState (n : Nat) : Test (n+4) (Fin (n+4)) where
  rule := fun c r => if c.isEnd then c.state else r .S
  mono := by intro c x y h; split; exact Dom.refl _; exact h _
  ok := fun q => decide ((fork n).initial ≤ q)
  up := fun {_ _} h g => decide_eq_true (Fin.le_trans (of_decide_eq_true g) h)

def delayedTest : Test 5 Bool where
  rule := fun c r => if c.isEnd then (c.state == 3 && r (.K true)) else true
  mono := by
    intro c x y h
    split
    · change _ = true → _ = true
      simp only [Bool.and_eq_true]
      exact fun w => ⟨w.1,h _ w.2⟩
    · exact Dom.refl _
  ok := id
  up := fun {_ _} h => h

def stress (n : Nat) (hn : 3 ≤ n) : Instance n where
  initial := ⟨2, by omega⟩
  transitions := Vector.ofFn fun i =>
    if i.val = 0 then (none,none)
    else if i.val = 1 then (some ⟨0, by omega⟩,none)
    else if i.val = 2 then (some ⟨1, by omega⟩,none)
    else (some i,some i)
  bad := Vector.replicate n false
  final := Vector.ofFn fun i => decide (i.val = 0)
  flags := Vector.replicate n (Vector.replicate n false)

-- Most states can begin a return on true, then finish on false.
def dense (n : Nat) (hn : 3 ≤ n) : Instance n where
  initial := ⟨2, by omega⟩
  transitions := Vector.ofFn fun i =>
    if i.val = 0 then (none,none)
    else if i.val = 1 then (some ⟨0, by omega⟩,none)
    else (some i,some ⟨1, by omega⟩)
  bad := Vector.replicate n false
  final := Vector.ofFn fun i => decide (i.val = 0)
  flags := Vector.replicate n (Vector.replicate n false)

def family {n : Nat} (h : 3 ≤ n) (I : Instance n) (trim : Bool) (name : String) :=
  runTest trim name I (initial I) (oneLetter (k := n) false ⟨0, by omega⟩ ⟨1, by omega⟩) 1 true

def runCase (trim : Bool) (name : String) : IO Unit := do
  if name == "overlap" then runTest trim name overlap (initial overlap) B3 1 true
  else if name == "blocked" then runTest trim name blocked (initial blocked) B3 1 false
  else if name == "delayed" then runTest trim name (fork 1) delayedTest (forkB 1) 1 true
  else if name == "ramp" then runTest trim name overlap ramp B3 1 true
  else if name == "fork8" then runTest trim name (fork 8) (lastState 8) (forkB 8) 1 true
  else if name == "chain2" then
    runTest trim name (chain 4 3) (finish (chain 4 3)) (oneLetter (k := 4) false 0 1) 2 true
  else if name == "dense256" then family (by omega) (dense 256 (by omega)) trim name
  else if name == "stress256" then family (by omega) (stress 256 (by omega)) trim name
  else if name == "stress512" then family (by omega) (stress 512 (by omega)) trim name
  else if name == "stress1024" then family (by omega) (stress 1024 (by omega)) trim name
  else throw (IO.userError s!"unknown case {name}")

end Subtail.FP.TrimBench

open Subtail.FP.TrimBench

def main (args : List String) : IO Unit := do
  match args with
  | ["baseline",name] => runCase false name
  | ["trim",name] => runCase true name
  | _ => throw (IO.userError "usage: bench baseline|trim case")
