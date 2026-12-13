import Subtail.FPPosetGroups
import Subtail.FPOverlapSelect

/-! Solve each demanded cut once inside the fallback. Previous interval
plans are optional shortcuts. A negative certificate at an actual input
is conclusive, exhaustion of a splitting plan is not. -/
namespace Subtail.FP.Poset
open RankQuery RankQueryFinishTrace Live
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool)

abbrev Row := {z : D × Thunk (List D) // z.2.get = Max.oldSolution I T B (a,z.1)}

def entry (x : D) : Row I T B a := ⟨(x,Overlap.cut I T B a x),rfl⟩

abbrev below (x y : Row I T B a) := x.val.1 ⊑ y.val.1

def read (q : Fin k) (x : Row I T B a) := probe I T B a x.val.1 x.val.2.get q

theorem read_eq (q : Fin k) (x : Row I T B a) :
    read I T B a q x = (stop I T B a q).1 x.val.1 := by
  rw [read,x.property,probe_eq]

theorem monotone (q : Fin k) {x y : Row I T B a} (h : below I T B a x y) :
    read I T B a q x ⊑ read I T B a q y := by
  rw [read_eq,read_eq]
  exact increasing I T B a q h

abbrev Index := Nat × Groups (Row I T B a)

/-- Delay even the enumeration, particularly for lifted domains. -/
def index : Thunk (Index I T B a) :=
  Thunk.mk fun _ =>
    let xs := EnumF.all.map (entry I T B a)
    (xs.length,build (below I T B a) xs.length xs)

def full (idx : Thunk (Index I T B a)) (q p : Fin k) : Bool :=
  let t := idx.get
  run Dom.le (read I T B a q) (read I T B a p) t.1 t.2

theorem full_iff (q p : Fin k) :
    full I T B a (index I T B a) q p = true ↔ stop I T B a q ⊑ stop I T B a p := by
  let xs := EnumF.all.map (entry I T B a)
  have e := run_iff (below I T B a) Dom.le (read I T B a q) (read I T B a p)
    (fun _ => Dom.refl _) (fun h g => Dom.trans h g) (fun h g => Dom.trans h g)
    (monotone I T B a q) (monotone I T B a p) xs.length xs (Nat.le_refl _)
  refine e.trans ?_
  constructor
  · intro h
    have le : ∀ x, (stop I T B a q).1 x ⊑ (stop I T B a p).1 x := by
      intro x
      have hx := h _ (List.mem_map.mpr ⟨x,EnumF.mem _,rfl⟩)
      rw [read_eq,read_eq] at hx
      exact hx
    exact ⟨le,le⟩
  · intro h x _
    rw [read_eq,read_eq]
    exact h.1 _

def endpoints (t : Overlap.Tree D (List D)) (q p : Fin k) : Bool :=
  match t with
  | .cell l h low high _ =>
    let atRow := fun x v => decide (probe I T B a x v q ⊑ probe I T B a x v p)
    atRow l low.get && atRow h high.get

theorem endpoints_pass (s : Overlap.Scheme D) (q p : Fin k)
    (le : stop I T B a q ⊑ stop I T B a p) :
    endpoints I T B a (Overlap.compareAt I T B a s) q p = true := by
  have ok (x : D) :
      probe I T B a x (Overlap.cut I T B a x).get q ⊑
        probe I T B a x (Overlap.cut I T B a x).get p := by
    change probe I T B a x (Max.oldSolution I T B (a,x)) q ⊑
      probe I T B a x (Max.oldSolution I T B (a,x)) p
    rw [probe_eq,probe_eq]
    exact le.1 x
  unfold Overlap.compareAt
  cases s.depth <;> simp [Overlap.prepare,endpoints,ok]

abbrev Guide (D : Type) [Dom D] := Option (Overlap.Scheme D × Overlap.Tree D (List D))

def guide (plan : Overlap.Plan D) : Guide D :=
  plan.map fun s => (s,Overlap.compareAt I T B a s)

def compareAt (fast : Guide D) (idx : Thunk (Index I T B a)) (q p : Fin k) : Bool :=
  match fast with
  | none => full I T B a idx q p
  | some (s,t) =>
    Overlap.test (probe I T B a) s.depth t q p ||
      (endpoints I T B a t q p && full I T B a idx q p)

theorem compare_iff (plan : Overlap.Plan D) (q p : Fin k) :
    compareAt I T B a (guide I T B a plan) (index I T B a) q p = true ↔
      stop I T B a q ⊑ stop I T B a p := by
  cases plan with
  | none => exact full_iff I T B a q p
  | some s =>
    simp only [guide,Option.map,compareAt,Bool.or_eq_true,Bool.and_eq_true,full_iff,
      Overlap.compare_eq]
    constructor
    · rintro (pass | ⟨_,h⟩)
      · have le := fun x => Overlap.sound s (increasing I T B a q) (increasing I T B a p)
          _ _ _ pass x (Dom.low x) (s.greatest x)
        exact ⟨le,le⟩
      · exact h
    · exact fun h => Or.inr ⟨endpoints_pass I T B a s q p h,h⟩

end Subtail.FP.Poset
