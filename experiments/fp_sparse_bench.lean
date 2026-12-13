import Subtail.FPSparseCheck
import Subtail.FPTerminal

/-! Same inputs as fp_max_bench.lean, plus delayed separation and an orbit
that reaches every input. Times exclude setup and the separate row audit. -/
namespace Subtail.FP.SparseBench
open RankQuery
variable {k : Nat} {D : Type} [Dom D] [EnumF D]

@[noinline] def evaluate (sparse : Bool) (I : Instance k) (T : Test k D) (B : Reference k) :=
  if sparse then Sparse.check I T B else Max.check I T B true

def sample (round : Nat) (name : String) (n : Nat) (I : Instance k)
    (T : Test k D) (B : Reference k) (expected : Bool) : IO Unit := do
  unless RankQueryDecision.safeReferenceCheck I B do throw (IO.userError "unsafe input")
  for sparse in (if round % 2 == 1 then [false,true] else [true,false]) do
    let t ← IO.monoNanosNow
    for _ in [:n] do
      unless evaluate sparse I T B == expected do throw (IO.userError s!"failed {name} {sparse}")
    let elapsed := (← IO.monoNanosNow) - t
    let mode := if sparse then "sparse" else "max"
    IO.println s!"{round},{name},{mode},{n},{elapsed / n}"
    (← IO.getStdout).flush

def audit (name : String) (I : Instance k) (T : Test k D) (B : Reference k) : IO Unit := do
  let left := Sparse.run I T B false []
  let right := Sparse.run I T B true []
  IO.println s!"{name},{(EnumF.all (D := D)).length},{left.2.length},{right.2.length},{left.1}"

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

/-- The two returns labelled 010 agree on false. Their endpoint responses
are identity and constant false. Only state 3 can win after the restart. -/
def delayed : Test 5 Bool where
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

def inc (x : Fin 8) : Fin 8 := ⟨min 7 (x.val + 1),by omega⟩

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

def auditAll : IO Unit := do
  unless (Sparse.run blocked (initial blocked) B false []).2.isEmpty do
    throw (IO.userError "blocked branch requested an input")
  unless (Sparse.run (fork 1) delayed (ref 1) true []).2 == [true,false] do
    throw (IO.userError "missing delayed input")
  unless (Sparse.run overlap ramp B false []).2.reverse == List.finRange 8 do
    throw (IO.userError "incomplete ramp")
  IO.println "case,domain,zero_rows,one_rows,zero_accepts"
  audit "overlap" overlap (initial overlap) B
  audit "cycle" overlap (cycleOnly 3) B
  audit "failure" overlap (back 3) B
  audit "longer" longer (initial longer) C
  audit "longcycle" longer (cycleOnly 4) C
  audit "blocked" blocked (initial blocked) B
  audit "delayed" (fork 1) delayed (ref 1)
  audit "ramp" overlap ramp B
  for n in [1,4,8] do audit s!"fork{n+4}" (fork n) (lastState n) (ref n)
  audit "finish" overlap (finish overlap) B

def paired (round : Nat) : IO Unit := do
  sample round "overlap" 10 overlap (initial overlap) B true
  sample round "cycle" 10 overlap (cycleOnly 3) B false
  sample round "failure" 10 overlap (back 3) B true
  sample round "longer" 10 longer (initial longer) C true
  sample round "longcycle" 10 longer (cycleOnly 4) C false
  sample round "blocked" 10 blocked (initial blocked) B false
  sample round "delayed" 10 (fork 1) delayed (ref 1) true
  sample round "ramp" 1 overlap ramp B true
  for n in [1,4,8] do
    sample round s!"fork{n+4}" 1 (fork n) (lastState n) (ref n) true
  sample round "finish" 1 overlap (finish overlap) B true

end Subtail.FP.SparseBench
open Subtail.FP.SparseBench

def main (args : List String) : IO Unit := do
  if args == ["rows"] then auditAll
  else
    let n := (args.head?.bind String.toNat?).getD 1
    IO.println "round,case,mode,calls,ns_per_check"
    for j in [:n] do paired (j+1)
