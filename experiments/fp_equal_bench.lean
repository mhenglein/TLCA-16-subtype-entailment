import EqualWitness

/-! Time full native decisions. In separate processes also inspect which
stops survive and count the forced cut calculations in the selector. -/
namespace Subtail.FP.EqualBench
open RankQuery EqualWitness
open scoped Subtail.FP.Overlap
variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Nest.Code D]

@[noinline] def evaluate (new : Bool) (I : Instance k) (T : Test k D)
    (B : Reference k) (m : Equal.Method I T) (plan : Overlap.Plan D) : Bool :=
  if new then Equal.check I T B m plan 1 else Poset.check I T B 1 plan

def run (name mode : String) (inspect : Bool) (I : Instance k) (T : Test k D)
    (B : Reference k) (m : Equal.Method I T) (plan : Overlap.Plan D)
    (kept : Nat) (answer : Bool) : IO Unit := do
  unless RankQueryDecision.safeReferenceCheck I B do
    throw (IO.userError s!"unsafe reference in {name}")
  let new := mode == "equal"
  if inspect then
    let qs := Live.stopsAt I B true
    let rs := if new then Equal.chosen I T B true m else Poset.chosen I T B true plan
    unless qs.map Fin.val == [3,4] && rs.map Fin.val == [kept] do
      throw (IO.userError s!"{name},{mode}: {qs} -> {rs}")
    IO.println s!"{name},{mode},{kept}"
  else
    let start ← IO.monoNanosNow
    let result := evaluate new I T B m plan
    unless result == answer do throw (IO.userError s!"wrong decision on {name}")
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"{name},{mode},{result},{elapsed}"

def runCopy (name mode : String) (inspect : Bool) (n : Nat) : IO Unit :=
  let plan : Overlap.Plan (Fin (n+1) × Bool) :=
    Overlap.fromCap (some ⟨(Fin.last n,true),fun _ => ⟨Fin.le_last _,fun _ => rfl⟩⟩)
  run name mode inspect fork (copyRows n) (ref 0)
    (Equal.keyed fork _ (copyKey n) plan) plan 4 false

def runCycle (name mode : String) (inspect : Bool) (n : Nat) (extra accept : Bool) : IO Unit :=
  let I := if accept then {cycle n extra with initial := ⟨4,by omega⟩} else cycle n extra
  run name mode inspect I (finish I) (ref n) (Equal.finishing I) (Overlap.finishPlan _)
    (if extra then 3 else 4) accept

def runHidden (name mode : String) (inspect : Bool) (g : Equal.Chain 62 → Equal.Chain 62)
    (hg : Equal.Monotone g) (kept : Nat) : IO Unit :=
  let plan := Overlap.chainPlan 63
  let T := maps id g Equal.monotone_id hg
  let e := mapKey id g Equal.monotone_id hg
  run name mode inspect fork T (ref 0) (Equal.keyed fork T e plan) plan kept false

def runCase (name mode : String) (inspect : Bool) : IO Unit :=
  match name with
  | "equal64" => runCopy name mode inspect 31
  | "equal512" => runCopy name mode inspect 255
  | "equal2048" => runCopy name mode inspect 1023
  | "hidden64" => runHidden name mode inspect id Equal.monotone_id 4
  | "lower64" => runHidden name mode inspect (Equal.lowerAt 37) (Equal.monotone_lowerAt _) 3
  | "finish5" => runCycle name mode inspect 0 false false
  | "finish6" => runCycle name mode inspect 1 false false
  | "finish7" => runCycle name mode inspect 2 false false
  | "late6" => runCycle name mode inspect 1 true false
  | "accept6" => runCycle name mode inspect 1 false true
  | _ => throw (IO.userError s!"unknown case {name}")

end Subtail.FP.EqualBench

def main (args : List String) : IO Unit := do
  match args with
  | mode :: name :: flags =>
    unless ["poset","equal"].contains mode && (flags.isEmpty || flags == ["inspect"]) do
      throw (IO.userError "usage: bench poset|equal case [inspect]")
    Subtail.FP.EqualBench.runCase name mode (!flags.isEmpty)
  | _ => throw (IO.userError "usage: bench poset|equal case [inspect]")
