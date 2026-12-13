import Subtail.ExpressionNormalization
import Subtail.SubtypeTerminalBridge
import Subtail.InfiniteDecision

/-!
Total entailment for finite expressions over bottom and binary product.
The specification ranges over arbitrary, possibly infinite trees. The finite
algorithms use no witness bound or quantitative closure assumption.
-/
namespace Subtail.EntailmentDecision

open TreeSemantics ExpressionNormalization SummaryAutomaton
open SubtypeTerminalBridge AbsorbingTerminal InfiniteDecision RankQueryDecision

variable {n : Nat}

/-- The complete two-branch backend for normalized variable queries. -/
def rawNormalizedEntailsCheck (C : List (Constraint n)) (a b : Fin n) : Bool :=
  let I := summaryInstance C a b
  !(infiniteWitnessCheck I || terminalWitnessCheck (terminalize I))

theorem rawNormalizedEntailsCheck_correct (C : List (Constraint n)) (a b : Fin n) :
    rawNormalizedEntailsCheck C a b = true ↔ Entails C a b := by
  have fail := not_entails_iff_infinite_or_terminal C a b
  rw [← infiniteWitnessCheck_correct _ (summary_absorbing C a b),
      ← Bool.or_eq_true] at fail
  simpa [rawNormalizedEntailsCheck] using (not_congr fail).symm

theorem entails_self (C : List (Constraint n)) (a : Fin n) : Entails C a a := by
  intro rho _ w h
  exact h

theorem entails_of_premise (C : List (Constraint n)) (a b : Fin n)
    (h : Constraint.leq a b ∈ C) : Entails C a b := by
  intro rho hm
  exact hm _ h

/-- Proved inexpensive cases avoid invoking the exhaustive backend needlessly.
The supplied empty-address test is sufficient only for a negative answer;
its failure always falls through to the complete backend. -/
def withShortcuts (C : List (Constraint n)) (a b : Fin n) (fallback : Unit → Bool) : Bool :=
  if a = b then true
  else if Constraint.leq a b ∈ C then true
  else if CanonicalReachability.satCheck C then
    if CanonicalReachability.separationCheck C a b [] then false
    else fallback ()
  else true

def normalizedEntailsCheck (C : List (Constraint n)) (a b : Fin n) : Bool :=
  withShortcuts C a b fun _ => rawNormalizedEntailsCheck C a b

theorem normalizedEntailsCheck_correct (C : List (Constraint n)) (a b : Fin n) :
    normalizedEntailsCheck C a b = true ↔ Entails C a b := by
  unfold normalizedEntailsCheck withShortcuts
  split
  · subst b
    simp [entails_self]
  split
  · next hp => simp [entails_of_premise C a b hp]
  split
  · split
    · next hw =>
        have h := (CanonicalReachability.not_entails_iff_exists_check C a b).mpr ⟨[], hw⟩
        simp [h]
    · exact rawNormalizedEntailsCheck_correct C a b
  · next hs =>
      have h := unsatisfiable_entails C a b (mt (CanonicalReachability.satCheck_correct C).mpr hs)
      simp [h]

/-- Total expression-level decision. Only finite syntax is normalized;
values of the variables are never unfolded or enumerated. -/
def entailsCheck (G : Input n) (s t : Expr n) : Bool :=
  normalizedEntailsCheck (normalized G s t)
    ((naming G s t).ref s) ((naming G s t).ref t)

/-- The complete input language, with no satisfiability, regularity, witness
bound, or absorption hypothesis on the caller. -/
theorem entailsCheck_correct (G : Input n) (s t : Expr n) :
    entailsCheck G s t = true ↔ ExprEntails G s t := by
  rw [entailsCheck, normalizedEntailsCheck_correct]
  exact (normalize_entails_iff G s t).symm

theorem entailsCheck_false_iff (G : Input n) (s t : Expr n) :
    entailsCheck G s t = false ↔ ¬ ExprEntails G s t := by
  simpa only [Bool.eq_false_iff] using not_congr (entailsCheck_correct G s t)

end Subtail.EntailmentDecision
