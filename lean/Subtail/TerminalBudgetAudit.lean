import Subtail.TerminalBudgetStarts

/-! Independent statement checks against the public constructors and Boolean tests. -/
namespace Subtail.TerminalBudgetAudit
open TerminalRealization SummaryAutomaton TerminalBudgetPilot

variable {k : Nat} (I : Instance k)
local notation "J" => summaryInstance (constraints I) (a I.initial) (v I.initial)

theorem checkNecessary (ht : TerminalFinal I) (w : Word) (L D : Nat) :
    necessaryCheck J w L D = necessaryCheck I w L D := by
  apply Bool.eq_iff_iff.mpr
  rw [necessaryCheck_correct, necessaryCheck_correct, necessary I ht]

theorem checkSufficient (ht : TerminalFinal I) (w : Word) (L D : Nat) :
    sufficientCheck J w L D = sufficientCheck I w L D := by
  apply Bool.eq_iff_iff.mpr
  rw [sufficientCheck_correct, sufficientCheck_correct, sufficient I ht]

/-- Independently state success via the Boolean test, including the split. -/
def acceptsTotal (A : Instance n) (t : Nat) : Prop :=
  ∃ w L D, L + D = t ∧ sufficientCheck A w L D = true

theorem leastTotal (ht : TerminalFinal I) :
    (∃ w, Witness I w) ↔ ∃ t, acceptsTotal I t ∧ acceptsTotal J t ∧
      ∀ s, acceptsTotal I s ∨ acceptsTotal J s → t ≤ s := by
  simp only [acceptsTotal, checkSufficient I ht, sufficientCheck_correct, or_self]
  change (∃ w, Witness I w) ↔ ∃ t, Successful I t ∧ Successful I t ∧
    ∀ s, Successful I s → t ≤ s
  rw [commonMinimum I ht]
  simp only [Minimum, successful I ht, and_self, and_self_left]

open TerminalBudgetStarts

/-- The same two terminal states, with or without one directed cross flag. -/
def twoStarts (flag : Bool) : Instance 2 where
  initial := 1
  transitions := #v[(none, none), (none, none)]
  bad := #v[false, false]
  final := #v[true, true]
  flags := #v[#v[false, flag], #v[false, false]]

private theorem terminal (flag : Bool) : TerminalFinal (twoStarts flag) := by
  cases flag <;> unfold TerminalFinal <;> decide

private theorem both : Nonempty (Subtype (fun _ : Fin 2 => True)) := ⟨⟨0, trivial⟩⟩

/-- Each diagonal query alone admits the empty word and zero budget.
There is no simultaneous model for that address. -/
theorem diagonalInsufficient :
    (∀ p : Fin 2, Sufficient (pair (twoStarts true) p p) [] 0 0) ∧
    ¬ SeparatesAll (twoStarts true) (fun _ => True) [] := by
  constructor
  · have ok : ∀ p : Fin 2, sufficientCheck (start (twoStarts true) p) [] 0 0 = true := by
      decide
    intro p
    exact (sufficient (start (twoStarts true) p) (terminal true) [] 0 0).mpr
      ((sufficientCheck_correct _ _ _ _).mp (ok p))
  · intro h
    have hn := (jointWitness _ _ (terminal true) both []).mpr h
    have hf := hn.2 ⟨0, trivial⟩ ⟨1, trivial⟩ 0 (by decide) 0 (by decide)
      (List.prefix_refl _) (.inl (by decide))
    exact Bool.false_ne_true hf

/-- Removing the one cross flag permits a shared model. -/
theorem sharedEmpty : SeparatesAll (twoStarts false) (fun _ => True) [] := by
  apply (jointWitness _ _ (terminal false) both []).mp
  constructor
  · have ok : ∀ p : Fin 2, admissibleCheck (start (twoStarts false) p) [] = true := by
      decide
    exact fun p => (admissibleCheck_correct _ _).mp (ok p)
  · intro p q j hj i hi _ _
    have eq : i = 0 ∧ j = 0 := by simp at hj; omega
    rw [eq.1, eq.2]
    have noFlag : ∀ x y : Fin 2, unflaggedCheck (twoStarts false) (some x) (some y) = true := by
      decide
    exact noFlag p q

end Subtail.TerminalBudgetAudit
