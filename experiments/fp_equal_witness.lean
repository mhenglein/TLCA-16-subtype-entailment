import Subtail.FPEqualEval
import Subtail.FPEqualLower
import Subtail.FPOverlapChain

/-! Legal extensions that test both the shortcuts and the lower bound. -/
namespace Subtail.FP.EqualWitness
open RankQuery RankQueryFinishTrace RankQueryCoverage
open scoped Subtail.FP.Overlap

def fork : Instance 5 where
  initial := 4
  transitions := #v[(none,none),(some 0,none),(none,some 1),(some 2,none),(some 2,none)]
  bad := Vector.replicate _ false
  final := #v[true,false,false,false,false]
  flags := Vector.replicate _ (Vector.replicate _ false)

def ref (n : Nat) := oneLetter (k := n + 5) false ⟨0, by omega⟩ ⟨1, by omega⟩

theorem safe : SafeReference fork (ref 0) :=
  (RankQueryDecision.safeReferenceCheck_correct _ _).mp (by decide)

theorem legal : Legal fork (ref 0) true 2 [(false,3)] ∧ Legal fork (ref 0) true 2 [(false,4)] :=
  ⟨⟨rfl,.more (by decide) rfl rfl (.last rfl)⟩,⟨rfl,.more (by decide) rfl rfl (.last rfl)⟩⟩

theorem compatible : Live.Sim fork 3 4 ∧ Live.Sim fork 4 3 :=
  ⟨fun b _ h => by cases b <;> exact h,fun b _ h => by cases b <;> exact h⟩

variable {D : Type} [Dom D] [EnumF D]

/-- Two arbitrary monotone maps at the two stops. -/
def maps (f g : D → D) (hf : Mono f) (hg : Mono g) : Test 5 D where
  rule c z := if c.isEnd then (if c.state.val = 3 then f else g) (z (.K true)) else z .S
  mono := by
    intro c x y h
    split
    · split
      · exact hf (h _)
      · exact hg (h _)
    · exact h _
  ok _ := false
  up := fun {_ _} _ => id

theorem realizes (f g : D → D) (hf : Mono f) (hg : Mono g) :
    Live.stop fork (maps f g hf hg) (ref 0) true 3 = (f,f) ∧
    Live.stop fork (maps f g hf hg) (ref 0) true 4 = (g,g) := ⟨rfl,rfl⟩

theorem fork_order (f g : D → D) (hf : Mono f) (hg : Mono g) :
    Poset.Dominated fork (maps f g hf hg) (ref 0) true 3 4 ↔ ∀ x, f x ⊑ g x := by
  unfold Poset.Dominated
  rw [(realizes f g hf hg).1, (realizes f g hf hg).2]
  exact ⟨fun h => h.2.1, fun h => ⟨compatible.1,h,h⟩⟩

def mapKey (f g : D → D) (hf : Mono f) (hg : Mono g) : Equal.EndRule (maps f g hf hg) where
  key c := c.state.val
  eval i z := (if i = 3 then f else g) (z (.K true))
  atEnd := by
    intro c h z
    simp only [maps,h,if_true]

def copyRows (n : Nat) : Test 5 (Fin (n+1) × Bool) where
  rule c z := if c.isEnd then z (.K true) else z .S
  mono := by intro c x y h; split <;> exact h _
  ok x := x.2
  up := fun {_ _} h => h.2

def copyKey (n : Nat) : Equal.EndRule (copyRows n) :=
  ⟨fun _ => 0, fun _ z => z (.K true), by intro c h z; simp [copyRows,h]⟩

theorem copy_tie (n : Nat) :
    Live.stop fork (copyRows n) (ref 0) true 3 = (id,id) ∧
    Live.stop fork (copyRows n) (ref 0) true 4 = (id,id) := ⟨rfl,rfl⟩

/-- State 4 feeds the cycle through 2 and 3. The optional final state
has a true edge to 3 and separates the stops at the last singleton. -/
def cycle (n : Nat) (extra : Bool) : Instance (n+5) where
  initial := ⟨0,by omega⟩
  transitions := Vector.ofFn fun i =>
    match i.val with
    | 0 => (none,none)
    | 1 => (some ⟨0,by omega⟩,some ⟨4,by omega⟩)
    | 2 => (some ⟨3,by omega⟩,some ⟨1,by omega⟩)
    | 3 | 4 => (some ⟨2,by omega⟩,none)
    | _ => (none,if extra && i.val == n+4 then some ⟨3,by omega⟩ else none)
  bad := Vector.replicate _ false
  final := Vector.ofFn fun i => decide (i.val = 0)
  flags := Vector.replicate _ (Vector.replicate _ false)

theorem cycle_safe (e : Bool) : SafeReference (cycle 1 e) (ref 1) := by
  apply (RankQueryDecision.safeReferenceCheck_correct _ _).mp
  cases e <;> decide

theorem cycle_legal (e : Bool) :
    Legal (cycle 1 e) (ref 1) true 2 [(false,3)] ∧
    Legal (cycle 1 e) (ref 1) true 2 [(false,4)] :=
  ⟨⟨rfl,.more (by decide) rfl rfl (.last rfl)⟩,⟨rfl,.more (by decide) rfl rfl (.last rfl)⟩⟩

end Subtail.FP.EqualWitness
