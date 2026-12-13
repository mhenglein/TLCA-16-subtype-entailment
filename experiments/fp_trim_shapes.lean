import Subtail.FPTrimBound

/-! Stress and dense families from the native benchmark. Count the actual stored
entries and labelled arcs separately from timing and peak RSS. -/
namespace Subtail.FP.TrimShapes
open RankQuery Recover

def family (dense : Bool) (n : Nat) (hn : 3 ≤ n) : Instance n where
  initial := ⟨2, by omega⟩
  transitions := Vector.ofFn fun i =>
    if i.val = 0 then (none,none)
    else if i.val = 1 then (some ⟨0, by omega⟩,none)
    else if dense then (some i,some ⟨1, by omega⟩)
    else if i.val = 2 then (some ⟨1, by omega⟩,none)
    else (some i,some i)
  bad := Vector.replicate n false
  final := Vector.ofFn fun i => decide (i.val = 0)
  flags := Vector.replicate n (Vector.replicate n false)

def initial {k : Nat} (I : Instance k) : Test k Bool where
  rule := fun c _ => c.state == I.initial
  mono := fun _ {_ _} _ => Dom.refl _
  ok := id
  up := fun {_ _} h => h

def report (dense : Bool) {n : Nat} (I : Instance n) (B : Reference n) (a : Bool) (s : List Bool)
    (g : Graph B s) (c : Trim.Cache I (initial I) B a s) : IO Unit := do
  let u := g.2.length
  let v := c.val.2.length
  let p := (g.2.flatMap Prod.snd).length
  let q := (c.val.2.flatMap Prod.snd).length
  let name := if dense then "dense" else "stress"
  let extra := if n > 3 && !s.isEmpty then 1 else 0
  let old := if dense then (2*n+extra,2*n-3) else (2*n-1,2*n-4)
  let live := if dense then (2*n-4,n-2) else (1,0)
  unless (u,p) == old && (v,q) == (if a == dense then live else (0,0)) do
    throw (IO.userError s!"unexpected shape {name} {n} {a} {s} {u} {p} {v} {q}")
  IO.println s!"{name},{n},{a},{s.length},{u},{p},{v},{q}"
  (← IO.getStdout).flush

def run (dense : Bool) (n : Nat) (h : 3 ≤ n) : IO Unit := do
  let I := family dense n h
  let B := oneLetter (k := n) false ⟨0, by omega⟩ ⟨1, by omega⟩
  let T := initial I
  unless RankQueryDecision.safeReferenceCheck I B do throw (IO.userError "unsafe reference")
  for a in [false,true] do
    let g := Recover.model I T B a []
    let c := Trim.initial I T B a
    report dense I B a [] g c
    if a == dense then
      let g1 := refineGraph I T B a [] false g
      let c1 := Trim.add I T B a [] false c
      report dense I B a [false] g1 c1
      let g2 := refineGraph I T B a [false] true g1
      let c2 := Trim.add I T B a [false] true c1
      report dense I B a [true,false] g2 c2
    unless (Trim.leaf I T B a).2 == (if a == dense then [true,false] else []) do
      throw (IO.userError "unexpected requests")

end Subtail.FP.TrimShapes
open Subtail.FP.TrimShapes in
def main : IO Unit := do
  IO.println "family,states,bit,rows,old_vertices,old_edges,new_vertices,new_edges"
  run true 256 (by omega)
  for n in [3,16,256,512,1024] do
    if h : 3 ≤ n then run false n h
