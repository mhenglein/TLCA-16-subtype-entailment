import Std

/-!
The black-box lower bound for equality on a finite chain.  A decision tree
may query both maps at one point and choose its next query from that answer.
-/

namespace Subtail.FP.Equal

def Monotone {α β : Type} [LE α] [LE β] (f : α → β) : Prop :=
  ∀ ⦃left right⦄, left ≤ right → f left ≤ f right

inductive DecisionTree (α β : Type) where
  | leaf (answer : Bool)
  | query (point : α) (next : β → DecisionTree α β)

def run {α β : Type} : DecisionTree α β → (α → β) → Bool
  | .leaf answer, _ => answer
  | .query point next, oracle => run (next (oracle point)) oracle

def Visits {α β : Type} (point : α) : DecisionTree α β → (α → β) → Prop
  | .leaf _, _ => False
  | .query queried next, oracle =>
      point = queried ∨ Visits point (next (oracle queried)) oracle

theorem run_eq_of_agree_on_visits {α β : Type}
    (tree : DecisionTree α β) (left right : α → β)
    (hagree : ∀ point, Visits point tree left → left point = right point) :
    run tree left = run tree right := by
  induction tree generalizing left right with
  | leaf answer => rfl
  | query queried next ih =>
      have hquery : left queried = right queried := hagree queried (Or.inl rfl)
      change run (next (left queried)) left = run (next (right queried)) right
      rw [← hquery]
      apply ih
      intro point hpoint
      exact hagree point (Or.inr hpoint)

abbrev Chain (n : Nat) := Fin (n + 2)

def Exact {n : Nat} (tree : DecisionTree (Chain n) (Chain n × Chain n)) : Prop :=
  ∀ (f g : Chain n → Chain n), Monotone f → Monotone g →
    run tree (fun point => (f point, g point)) =
      decide (∀ point, f point ≤ g point)

def lowerAt {n : Nat} (cut : Chain n) (point : Chain n) : Chain n :=
  if point = cut then ⟨cut.val - 1, by omega⟩ else point

def zeroPoint (n : Nat) : Chain n := ⟨0, by omega⟩

def onePoint (n : Nat) : Chain n := ⟨1, by omega⟩

def raiseZero {n : Nat} (point : Chain n) : Chain n :=
  if point = zeroPoint n then onePoint n else point

theorem monotone_id {n : Nat} : Monotone (id : Chain n → Chain n) :=
  fun _ _ le => le

theorem monotone_lowerAt {n : Nat} (cut : Chain n) : Monotone (lowerAt cut) := by
  intro left right le
  unfold lowerAt
  split <;> split <;> simp only [Chain,Fin.le_def,Fin.ext_iff] at * <;> omega

theorem monotone_raiseZero {n : Nat} : Monotone (raiseZero (n := n)) := by
  intro left right le
  unfold raiseZero zeroPoint onePoint
  split <;> split <;> simp only [Chain,Fin.le_def,Fin.ext_iff] at * <;> omega

variable {n : Nat} (tree : DecisionTree (Chain n) (Chain n × Chain n)) (hexact : Exact tree)
include hexact

/-- A negative instance that agrees with the identity pair away from
one point forces the tree to visit that point on the positive instance. -/
theorem forced (cut : Chain n) (f g : Chain n → Chain n)
    (hf : Monotone f) (hg : Monotone g) (fail : ¬ f cut ≤ g cut)
    (agree : ∀ x, x ≠ cut → (x,x) = (f x,g x)) :
    Visits cut tree (fun x => (x,x)) := by
  apply Classical.byContradiction
  intro missed
  have same := run_eq_of_agree_on_visits tree (fun x => (x,x)) (fun x => (f x,g x))
    (fun x hx => agree x fun e => missed (e ▸ hx))
  have pass : run tree (fun x => (x,x)) = true := by
    simpa using hexact id id monotone_id monotone_id
  rw [same, hexact f g hf hg] at pass
  exact fail (of_decide_eq_true pass cut)

theorem every_point_visited (cut : Chain n) :
    Visits cut tree (fun x => (x,x)) := by
  by_cases hz : cut = zeroPoint n
  · subst cut
    apply forced tree hexact _ raiseZero id monotone_raiseZero monotone_id
    · simp [raiseZero,zeroPoint,onePoint]
    · intro x h
      simp [raiseZero,h]
  · apply forced tree hexact cut id (lowerAt cut) monotone_id (monotone_lowerAt cut)
    · simp only [id_eq,lowerAt,if_true]
      simp only [zeroPoint,Chain,Fin.le_def,Fin.ext_iff] at hz ⊢
      omega
    · intro x h
      simp [lowerAt,h]

end Subtail.FP.Equal
