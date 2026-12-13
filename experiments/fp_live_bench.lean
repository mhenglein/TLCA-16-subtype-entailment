import Subtail.FPLiveEval

/-! Native comparison for live-class substitution. Every invocation evaluates
one fixed query in a fresh process. The timer brackets only the forced
Boolean decision and its answer check. -/
namespace Subtail.FP.LiveBench
open RankQuery
variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Nest.Code D]

def boolCap : Live.Cap Bool :=
  some ⟨true, by intro x _; rfl⟩

instance (n : Nat) : Dom (Fin (n+1)) where
  le := (· ≤ ·)
  dec := fun a b => inferInstanceAs (Decidable (a ≤ b))
  refl := Fin.le_refl
  trans := Fin.le_trans
  anti := Fin.le_antisymm
  bot := 0
  low := Fin.zero_le

def finCap (n : Nat) : Live.Cap (Fin (n + 1)) :=
  some ⟨Fin.last n, by intro x; exact Fin.le_last _⟩

@[noinline] def evaluate (live : Bool) (I : Instance k) (T : Test k D)
    (B : Reference k) (n : Nat) (cap : Live.Cap D) : Bool :=
  if live then Live.check I T B n cap else Trim.check I T B n

def runTest (name : String) (live : Bool) (I : Instance k) (T : Test k D)
    (B : Reference k) (n : Nat) (cap : Live.Cap D) (expected : Bool) : IO Unit := do
  unless RankQueryDecision.safeReferenceCheck I B do
    throw (IO.userError s!"unsafe reference in {name}")
  let started ← IO.monoNanosNow
  let result := evaluate live I T B n cap
  unless result == expected do
    throw (IO.userError s!"wrong result in {name}")
  let elapsed := (← IO.monoNanosNow) - started
  let mode := if live then "live" else "trim"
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

def dense (n : Nat) (hn : 3 ≤ n) : Instance n where
  initial := ⟨2, by omega⟩
  transitions := Vector.ofFn fun i =>
    if i.val = 0 then (none,none)
    else if i.val = 1 then (some ⟨0, by omega⟩,none)
    else (some i,some ⟨1, by omega⟩)
  bad := Vector.replicate n false
  final := Vector.ofFn fun i => decide (i.val = 0)
  flags := Vector.replicate n (Vector.replicate n false)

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

def runFinish (name : String) (live : Bool) : IO Unit := do
  let I := chain 4 3
  let B := oneLetter (k := 4) false 0 1
  runTest name live I (finish I) B 2 (Live.finishCap 4) true

def runCase (live : Bool) (name : String) : IO Unit := do
  if name == "overlap" then runTest name live overlap (initial overlap) B3 1 boolCap true
  else if name == "blocked" then runTest name live blocked (initial blocked) B3 1 boolCap false
  else if name == "delayed" then runTest name live (fork 1) delayedTest (forkB 1) 1 boolCap true
  else if name == "ramp" then runTest name live overlap ramp B3 1 (finCap 7) true
  else if name == "crossing" then runTest name live (fork 1) (crossingTest 1) (forkB 1) 1 (finCap 2) true
  else if name == "incomparable" then
    runTest name live (fork 1) incomparableTest (forkB 1) 1
      (some ⟨(true,true), by intro x; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩) true
  else if name == "chain2" then runFinish name live
  else if name == "fork8" then runTest name live (fork 8) (lastState 8) (forkB 8) 1 (finCap 11) true
  else if name == "fork64" then runTest name live (fork 64) (lastState 64) (forkB 64) 1 (finCap 67) true
  else if name == "fork256" then runTest name live (fork 256) (lastState 256) (forkB 256) 1 (finCap 259) true
  else if name == "fork512" then runTest name live (fork 512) (lastState 512) (forkB 512) 1 (finCap 515) true
  else if name == "fork1024" then runTest name live (fork 1024) (lastState 1024) (forkB 1024) 1 (finCap 1027) true
  else if name == "dense256" then runTest name live (dense 256 (by omega)) (initial (dense 256 (by omega))) (oneLetter (k := 256) false 0 1) 1 boolCap true
  else if name == "stress256" then runTest name live (stress 256 (by omega)) (initial (stress 256 (by omega))) (oneLetter (k := 256) false 0 1) 1 boolCap true
  else throw (IO.userError s!"unknown case {name}")

-- Count stored vertices independently of the decision timer. For the
-- fork there is just one nonterminal key, shared by every suffix.
def counts (n : Nat) (s : List (Fin (n+4))) (old new : Recover.Graph (forkB n) s) : IO Unit := do
  let before := (Recover.entries (fork n) (forkB n) true s old).length
  let after := (Recover.entries (fork n) (forkB n) true s new).length
  let v := old.2.length
  let w := new.2.length
  unless before == (if s.isEmpty then 1 else n+1) && after == 1 &&
      old.1.length == n+1 && new.1.length == 1 && v == n+1+before && w == 2 do
    throw (IO.userError s!"unexpected fork shape {n} {s.length} {v} {w} {before} {after}")
  IO.println s!"{n},{n+4},{s.length},{old.1.length},{new.1.length},{before},{after},{v},{w}"

def inspectFork (n : Nat) : IO Unit := do
  let I := fork n
  let B := forkB n
  let T := lastState n
  let top := I.initial
  let cap : Live.Cap (Fin (n+4)) := finCap (n+3)
  let old := Trim.initial I T B true
  let new := Live.initial I T B true cap
  counts n [] old.val new.val
  let u := Trim.add I T B true [] 0 old
  let v := Live.add I T B true cap [] 0 new
  counts n [0] u.val v.val
  let u' := Trim.add I T B true [0] top u
  let v' := Live.add I T B true cap [0] top v
  counts n [top,0] u'.val v'.val
  let ts := Recover.entries I B true [top,0] v'.val
  unless ts.map (fun t => (t 0,t 1)) == [((top,top),(top,top))] do
    throw (IO.userError "wrong replacement at the shared key")

def controls : IO Unit := do
  let I := fork 1
  let B := forkB 1
  let cap := finCap 2
  let T := crossingTest 1
  unless Live.chosen I T B true cap == [3,4] &&
      Live.chosen I (crossingTest 0) B true cap == [3] &&
      Live.chosen I (lastState 1) B true none == [3,4] do
    throw (IO.userError "unexpected crossing, tie or missing-cap choice")
  let a := Live.initial I T B true cap
  let b := Live.add I T B true cap [] 0 a
  let c := Live.add I T B true cap [0] 2 b
  let ts := Live.fetch I T B true cap [2,0] c
  unless ts.length == 2 && ts.any (fun t => t 0 == (2,2) && t 1 == (2,0)) do
    throw (IO.userError "lost the crossing response")
  let different := {I with transitions :=
    #v[(none,none),(some 0,none),(none,some 1),(some 2,some 4),(some 2,none)]}
  unless Live.chosen different (lastState 1) B true (finCap 4) == [3,4] do
    throw (IO.userError "ignored a transition mismatch")
  let direct := {I with transitions :=
    #v[(none,none),(some 0,none),(none,none),(some 1,none),(some 1,none)]}
  unless RankQueryDecision.safeReferenceCheck direct B &&
      Live.chosen direct (lastState 1) B false (finCap 4) == [4] &&
      Live.check direct (lastState 1) B 1 (finCap 4) && Trim.check direct (lastState 1) B 1 do
    throw (IO.userError "lost a one-letter extension")

def shapes : IO Unit := do
  controls
  IO.println "fork,states,rows,trim_stops,live_stops,trim_entries,live_entries,trim_vertices,live_vertices"
  for n in [1,8,64,256,512,1024] do inspectFork n

end Subtail.FP.LiveBench

open Subtail.FP.LiveBench

def main (args : List String) : IO Unit := do
  match args with
  | ["trim",name] => runCase false name
  | ["live",name] => runCase true name
  | ["shapes"] => shapes
  | _ => throw (IO.userError "usage: bench trim|live case")
