import Subtail.FPPosetEval
import Subtail.FPPosetArms
import Subtail.FPOverlapChain

/-! Time a forced decision. Collect graph and cut counts separately. -/
namespace Subtail.FP.PosetBench
open RankQuery PosetArms
open scoped Subtail.FP.Overlap
variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Nest.Code D]

@[noinline] def evaluate (exactMode : Bool) (I : Instance k) (T : Test k D)
    (B : Reference k) (n : Nat)
    (plan : Overlap.Plan D) : Bool :=
  if exactMode then Poset.check I T B n plan else Overlap.check I T B n plan

def runTest (name : String) (exactMode : Bool) (I : Instance k) (T : Test k D)
    (B : Reference k) (n : Nat)
    (plan : Overlap.Plan D) (expected : Bool) : IO Unit := do
  unless RankQueryDecision.safeReferenceCheck I B do
    throw (IO.userError s!"unsafe reference in {name}")
  let started ← IO.monoNanosNow
  let result := evaluate exactMode I T B n plan
  unless result == expected do
    throw (IO.userError s!"wrong result in {name}")
  let elapsed := (← IO.monoNanosNow) - started
  let mode := if exactMode then "poset" else "overlap"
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

def oneReturn : Instance 3 := chain 3 2
def blocked : Instance 3 := {oneReturn with bad := #v[false,false,true]}
def B3 := oneLetter (k := 3) false 0 1

def initial (I : Instance k) : Test k Bool where
  rule := fun c _ => c.state == I.initial
  mono := fun _ {_ _} _ => Dom.refl _
  ok := id
  up := fun {_ _} h => h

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

def diamond (cross : Bool) : Test 5 (Bool × Bool) where
  rule c z :=
    let t := z (.K true)
    if c.isEnd then
      if c.state == 4 then (t.1,false)
      else if cross then (t.2,false) else (t.1 && t.2,false)
    else z .S
  mono := by
    intro c x y h
    have le := h (.K true)
    dsimp
    split
    · split
      · exact ⟨le.1,Dom.refl _⟩
      · split
        · exact ⟨le.2,Dom.refl _⟩
        · refine ⟨?_,Dom.refl _⟩
          intro hxy
          simp only [Bool.and_eq_true] at hxy ⊢
          exact ⟨le.1 hxy.1,le.2 hxy.2⟩
    · exact h _
  ok x := x.1
  up := fun {_ _} h => h.1

def boxPlan : Overlap.Plan (Bool × Bool) :=
  Overlap.fromCap (some ⟨(true,true),fun _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩)

def equalRows : Test 5 (Fin 32 × Bool) where
  rule c z := if c.isEnd then z (.K true) else z .S
  mono := by intro c x y h; split <;> exact h _
  ok x := x.2
  up := fun {_ _} h => h.2

def equalPlan : Overlap.Plan (Fin 32 × Bool) :=
  Overlap.fromCap (some ⟨(31,true),fun _ => ⟨Fin.le_last _,fun _ => rfl⟩⟩)

def runArms (name : String) (m : Bool) (n : Nat) : IO Unit :=
  runTest name m (fork n) (PosetArms.response n) (forkB n) 1 none true

def runCase (m : Bool) (name : String) : IO Unit := do
  if name == "one" then runTest name m oneReturn (initial oneReturn) B3 1 Overlap.boolPlan true
  else if name == "blocked" then runTest name m blocked (initial blocked) B3 1 Overlap.boolPlan false
  else if name == "chain2" then
    let I := chain 4 3
    runTest name m I (finish I) (oneLetter (k := 4) false 0 1) 2 (Overlap.finishPlan 4) true
  else if name == "diamond" then runTest name m (fork 1) (diamond false) (forkB 1) 1 boxPlan false
  else if name == "crossing" then runTest name m (fork 1) (diamond true) (forkB 1) 1 boxPlan false
  else if name == "equal64" then runTest name m (fork 1) equalRows (forkB 1) 1 equalPlan false
  else if name == "arms8" then runArms name m 8
  else if name == "arms32" then runArms name m 32
  else if name == "arms64" then runArms name m 64
  else if name == "arms128" then runArms name m 128
  else if name == "arms512" then runArms name m 512
  else throw (IO.userError s!"unknown case {name}")

def counts (n : Nat) (s : List (Arm n)) (old new : Recover.Graph (forkB n) s) : IO Unit := do
  let before := (Recover.entries (fork n) (forkB n) true s old).length
  let after := (Recover.entries (fork n) (forkB n) true s new).length
  unless before == (if s.isEmpty then 1 else n+1) && after == 1 &&
      old.1.length == n+1 && new.1.length == 1 && old.2.length == n+1+before && new.2.length == 2 do
    throw (IO.userError s!"unexpected graph size for arms{n} after {s.length} requests")
  IO.println s!"{n},{s.length},{old.1.length},{new.1.length},{before},{after},{old.2.length},{new.2.length}"

def inspectArms (n : Nat) : IO Unit := do
  let I := fork n
  let B := forkB n
  let T := PosetArms.response n
  let old := Overlap.initial I T B true none
  let new := Poset.initial I T B true none
  counts n [] old.val new.val
  let u := Overlap.add I T B true none [] Dom.bot old
  let v := Poset.add I T B true none [] Dom.bot new
  counts n [Dom.bot] u.val v.val
  let top := topRight n
  let u' := Overlap.add I T B true none [Dom.bot] top u
  let v' := Poset.add I T B true none [Dom.bot] top v
  counts n [top,Dom.bot] u'.val v'.val
  let ts := Recover.entries I B true [top,Dom.bot] v'.val
  unless ts.map (fun t => ((t 0).2.val.val,(t 1).2.val.val)) == [(8*(n+1),4*(n+1))] do
    throw (IO.userError s!"wrong representative for arms{n}")

def shapes : IO Unit := do
  let I := fork 1
  let B := forkB 1
  unless Overlap.chosen I (diamond false) B true boxPlan == [3,4] &&
      Poset.chosen I (diamond false) B true boxPlan == [4] &&
      Poset.chosen I (diamond true) B true boxPlan == [3,4] &&
      Poset.chosen I equalRows B true equalPlan == [4] do
    throw (IO.userError "wrong diamond, crossing or tie choice")
  IO.println "arms,rows,overlap_stops,poset_stops,overlap_entries,poset_entries,overlap_vertices,poset_vertices"
  for n in [1,8,32,64,128,512] do inspectArms n

/-- Instrument the groups separately from both shortcuts and the timer. -/
def traceCuts (name : String) (I : Instance k) (T : Test k D) (B : Reference k)
    (label : D → Nat) : IO Unit := do
  let rows := EnumF.all.map fun x : D =>
    (x,Thunk.mk fun _ =>
      dbg_trace "probe,{name},{label x}"
      (Overlap.cut I T B true x).get)
  let tree := Poset.build (fun u v : D × Thunk (List D) => u.1 ⊑ v.1) rows.length rows
  let read := fun q (x : D × Thunk (List D)) => Live.probe I T B true x.1 x.2.get q
  let kept := Live.prune (fun q p => Live.compatible I q p &&
    Poset.run Dom.le (read q) (read p) rows.length tree) (Live.stopsAt I B true)
  unless kept == [I.initial] do
    throw (IO.userError s!"unexpected selection for {name}")

def probes : IO Unit := do
  traceCuts "equal64" (fork 1) equalRows (forkB 1) (fun x => 2*x.1.val + x.2.toNat)
  for n in [8,32,64,128,512] do
    traceCuts s!"arms{n}" (fork n) (PosetArms.response n) (forkB n) (fun x => x.val.val)

end Subtail.FP.PosetBench

open Subtail.FP.PosetBench

def main (args : List String) : IO Unit := do
  match args with
  | ["overlap",name] => runCase false name
  | ["poset",name] => runCase true name
  | ["shapes"] => shapes
  | ["probes"] => probes
  | _ => throw (IO.userError "usage: bench overlap|poset case, shapes or probes")
