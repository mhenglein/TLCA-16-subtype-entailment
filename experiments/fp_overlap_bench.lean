import Subtail.FPOverlapEval
import Subtail.FPOverlapChain

/-! Native comparison for the overlapping-range dominance certificate.

Each invocation evaluates one fixed query in a fresh process. The timer
brackets only the forced Boolean decision and its answer check. -/
namespace Subtail.FP.OverlapBench
open RankQuery
open scoped Subtail.FP.Overlap

variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Nest.Code D]

def boolCap : Live.Cap Bool :=
  some ⟨true, by intro x _; rfl⟩

def finCap (n : Nat) : Live.Cap (Fin (n + 1)) :=
  some ⟨Fin.last n, by intro x; exact Fin.le_last _⟩

@[noinline] def evaluate (overlap : Bool) (I : Instance k) (T : Test k D)
    (B : Reference k) (n : Nat) (cap : Live.Cap D)
    (plan : Overlap.Plan D) : Bool :=
  if overlap then Overlap.check I T B n plan else Live.check I T B n cap

def runTest (name : String) (overlap : Bool) (I : Instance k) (T : Test k D)
    (B : Reference k) (n : Nat) (cap : Live.Cap D)
    (plan : Overlap.Plan D) (expected : Bool) : IO Unit := do
  unless RankQueryDecision.safeReferenceCheck I B do
    throw (IO.userError s!"unsafe reference in {name}")
  let started ← IO.monoNanosNow
  let result := evaluate overlap I T B n cap plan
  unless result == expected do
    throw (IO.userError s!"wrong result in {name}")
  let elapsed := (← IO.monoNanosNow) - started
  let mode := if overlap then "overlap" else "live"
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

def lastState (n : Nat) : Test (n+4) (Fin (n+4)) where
  rule := fun c r => if c.isEnd then c.state else r .S
  mono := by intro c x y h; split; exact Dom.refl _; exact h _
  ok := fun q => decide ((fork n).initial ≤ q)
  up := fun {_ _} h g => decide_eq_true (Fin.le_trans (of_decide_eq_true g) h)

def responseTest (n : Nat) : Test (n+4) (Fin (8*n+7+1)) where
  rule := fun c r => if c.isEnd then
    let offset := if c.state.val = n + 3 then 2 * (n + 1) else c.state.val - 3
    let base := (r (.K true)).val / 2
    ⟨base + offset, by
      have hc := c.state.isLt
      have hr := (r (.K true)).isLt
      dsimp [base, offset]
      by_cases hs : c.state.val = n + 3 <;> simp [hs] <;> omega⟩
    else r .S
  mono := by
    intro c x y h
    split
    · have hxy : (x (.K true)).val ≤ (y (.K true)).val := h _
      have hbase : (x (.K true)).val / 2 ≤ (y (.K true)).val / 2 :=
        Nat.div_le_div_right hxy
      exact Nat.add_le_add_right hbase _
    · exact h _
  ok := fun x => decide (2 * (n + 1) ≤ x.val)
  up := fun {_ _} h g =>
    decide_eq_true (Nat.le_trans (of_decide_eq_true g) h)

def closeTest (n : Nat) : Test 5 (Fin (n+1)) where
  rule c r := if c.isEnd then
    ⟨min n ((r (.K true)).val / 2 + (if c.state = 4 then 1 else 0)),by omega⟩
    else r .S
  mono := by
    intro c x y h
    split
    · have le : (x (.K true)).val ≤ (y (.K true)).val := h _
      change min n ((x (.K true)).val / 2 + _) ≤ min n ((y (.K true)).val / 2 + _)
      omega
    · exact h _
  ok x := decide (1 ≤ x.val)
  up := fun {_ _} h g => decide_eq_true (Nat.le_trans (of_decide_eq_true g) h)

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

def crossingTest (constant : Fin 3) : Test 5 (Fin 3) where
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

def incomparableTest : Test 5 (Bool × Bool) where
  rule := fun c _ => if c.isEnd then (c.state == 3, c.state == 4) else (false,false)
  mono := by intro c x y h; split <;> exact Dom.refl _
  ok := fun x => decide (x.1 || x.2)
  up := by
    intro x y h g
    simp only [decide_eq_true_eq, Bool.or_eq_true] at g ⊢
    rcases g with gx | gy
    · exact Or.inl (h.1 gx)
    · exact Or.inr (h.2 gy)

def overlapPlan (n : Nat) : Overlap.Plan (Fin (8*n+7+1)) :=
  Overlap.chainPlan (8*n+7)

def runFinish (name : String) (overlap : Bool) : IO Unit := do
  let I := chain 4 3
  let B := oneLetter (k := 4) false 0 1
  runTest name overlap I (finish I) B 2 (Live.finishCap 4)
    (Overlap.finishPlan 4) true

def runFork (name : String) (overlap : Bool) (n : Nat) : IO Unit :=
  runTest name overlap (fork n) (responseTest n) (forkB n) 1 (finCap (8*n+7))
    (overlapPlan n) true

def runCase (overlap : Bool) (name : String) : IO Unit := do
  if name == "one" then
    runTest name overlap oneReturn (initial oneReturn) B3 1 boolCap Overlap.boolPlan true
  else if name == "blocked" then
    runTest name overlap blocked (initial blocked) B3 1 boolCap Overlap.boolPlan false
  else if name == "delayed" then
    runTest name overlap (fork 1) delayedTest (forkB 1) 1 boolCap Overlap.boolPlan true
  else if name == "crossing" then
    runTest name overlap (fork 1) (crossingTest 1) (forkB 1) 1 (finCap 2)
      (Overlap.chainPlan 2) true
  else if name == "incomparable" then
    runTest name overlap (fork 1) incomparableTest (forkB 1) 1
      (some ⟨(true,true), by intro x; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩)
      (Overlap.fromCap (some ⟨(true,true), by intro x; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩)) true
  else if name == "chain2" then runFinish name overlap
  else if name == "separated" then
    runTest name overlap (fork 64) (lastState 64) (forkB 64) 1 (finCap 67)
      (Overlap.chainPlan 67) true
  else if name == "close256" then
    runTest name overlap (fork 1) (closeTest 255) (forkB 1) 1 (finCap 255)
      (Overlap.chainPlan 255) true
  else if name == "fork8" then runFork name overlap 8
  else if name == "fork64" then runFork name overlap 64
  else if name == "fork256" then runFork name overlap 256
  else if name == "fork512" then runFork name overlap 512
  else throw (IO.userError s!"unknown case {name}")

def counts (n : Nat) (s : List (Fin (8*n+7+1)))
    (old : Live.Cache (fork n) (responseTest n) (forkB n) true
      (finCap (8*n+7)) s)
    (new : Overlap.Cache (fork n) (responseTest n) (forkB n) true
      (overlapPlan n) s) : IO Unit := do
  let before := (Recover.entries (fork n) (forkB n) true s old.val).length
  let after := (Recover.entries (fork n) (forkB n) true s new.val).length
  unless before == (if s.isEmpty then 1 else n+1) && after == 1 &&
      old.val.1.length == n+1 && new.val.1.length == 1 &&
      old.val.2.length == n+1+before && new.val.2.length == 2 do
    throw (IO.userError s!"unexpected graph size for fork{n} after {s.length} requests")
  IO.println s!"{n},{s.length},{old.val.1.length},{new.val.1.length},{before},{after},{old.val.2.length},{new.val.2.length}"

def inspectFork (n : Nat) : IO Unit := do
  let I := fork n
  let B := forkB n
  let T := responseTest n
  let cap := finCap (8*n+7)
  let plan := overlapPlan n
  let old := Live.initial I T B true cap
  let new := Overlap.initial I T B true plan
  counts n [] old new
  let u := Live.add I T B true cap [] 0 old
  let v := Overlap.add I T B true plan [] 0 new
  counts n [0] u v
  let top : Fin (8*n+7+1) := Fin.last (8*n+7)
  let u' := Live.add I T B true cap [0] top u
  let v' := Overlap.add I T B true plan [0] top v
  counts n [top,0] u' v'

  let ts := Recover.entries I B true [top,0] v'.val
  let expected := (top.val / 2 + 2*(n+1),2*(n+1))
  unless ts.map (fun t => ((t 0).2.val,(t 1).2.val)) == [expected] do
    throw (IO.userError s!"wrong final responses for fork{n}")

def shapes : IO Unit := do
  let I := fork 1
  let B := forkB 1
  unless Overlap.chosen I (crossingTest 1) B true (Overlap.chainPlan 2) == [3,4] &&
      Overlap.chosen I (lastState 1) B true none == [3,4] &&
      Live.chosen I (closeTest 255) B true (finCap 255) == [3,4] &&
      Overlap.chosen I (closeTest 255) B true (Overlap.chainPlan 255) == [4] do
    throw (IO.userError "wrong crossing, missing plan or close comparison")
  IO.println "fork,rows,live_stops,overlap_stops,live_entries,overlap_entries,live_vertices,overlap_vertices"
  for n in [1,8,64,256,512] do inspectFork n

/-- Count forced rows independently of the decision timer. The trace
wraps each actual cut thunk passed to the shared comparison tree. -/
def traceCuts {n : Nat} (name : String) (I : Instance k)
    (T : Test k (Fin (n+1))) (B : Reference k) : IO Unit := do
  let s := Overlap.chain n
  let row := fun x : Fin (n+1) => Thunk.mk fun _ =>
    dbg_trace "probe,{name},{x.val}"
    (Overlap.cut I T B true x).get
  let tree := Overlap.prepare s row s.depth 0 s.top (row 0) (row s.top)
  let stops := Live.stopsAt I B true
  let kept := Live.prune (fun q p => Live.compatible I q p && Overlap.test (Live.probe I T B true) s.depth tree q p) stops
  unless kept == [I.initial] do
    throw (IO.userError s!"wrong representative in {name}")

def probes : IO Unit := do
  traceCuts "witness" (fork 1) (closeTest 7) (forkB 1)
  traceCuts "close256" (fork 1) (closeTest 255) (forkB 1)
  for n in [8,64,256,512] do
    traceCuts s!"fork{n}" (fork n) (responseTest n) (forkB n)

end Subtail.FP.OverlapBench

open Subtail.FP.OverlapBench

def main (args : List String) : IO Unit := do
  match args with
  | ["live",name] => runCase false name
  | ["overlap",name] => runCase true name
  | ["shapes"] => shapes
  | ["probes"] => probes
  | _ => throw (IO.userError "usage: bench live|overlap case")
