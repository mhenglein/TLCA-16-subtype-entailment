import Subtail.FPTerminal
import Subtail.TLCA16

/-!
Parallel decisions for a like-for-like comparison with the published proof.
The wrappers below adapt EntailmentDecision, EntailmentFast and ExplicitTopDecision
without editing their APIs. The independent proofs use FP.terminal_correct.
Only the final equality checks use correctness of both routes.
-/
namespace Subtail.FP.ReferenceCheck
open TreeSemantics ExpressionNormalization SummaryAutomaton
open SubtypeTerminalBridge AbsorbingTerminal InfiniteDecision
open EntailmentDecision (withShortcuts entails_self entails_of_premise)
variable {n : Nat}

def raw (C : List (Constraint n)) (a b : Fin n) : Bool :=
  let I := summaryInstance C a b
  !(infiniteWitnessCheck I || terminal (terminalize I))

theorem raw_correct (C : List (Constraint n)) (a b : Fin n) :
    raw C a b = true ↔ Entails C a b := by
  have fail := not_entails_iff_witness C a b
  rw [c031 _ (summary_absorbing C a b),
    ← terminal_correct _ (terminalize_terminal _),
    ← infiniteWitnessCheck_correct _ (summary_absorbing C a b), ← Bool.or_eq_true] at fail
  simpa [raw] using (not_congr fail).symm

def normalizedEntailsCheck (C : List (Constraint n)) (a b : Fin n) : Bool :=
  withShortcuts C a b fun _ => raw C a b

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
    · exact raw_correct C a b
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

end Subtail.FP.ReferenceCheck

namespace Subtail.FP.Fast
open TreeSemantics ExpressionNormalization
open EntailmentFast (positiveCheck positiveCheck_sound separationExists
  separationExists_sound candidatePaths)
variable {n : Nat}

def afterPositive (C : List (Constraint n))
    (cache : CanonicalReachabilityFast.Cache (CanonicalReachability.systemOf C))
    (a b : Fin n) (paths : List Word) : Bool :=
  if CanonicalReachabilityFast.satCheck C cache then
    if separationExists C cache a b paths then false
    else ReferenceCheck.raw C a b
  else true

theorem afterPositive_correct (C : List (Constraint n))
    (cache : CanonicalReachabilityFast.Cache (CanonicalReachability.systemOf C))
    (hc : CanonicalReachabilityFast.Correct (CanonicalReachability.systemOf C) cache)
    (a b : Fin n) (paths : List Word) :
    afterPositive C cache a b paths = true ↔ Entails C a b := by
  cases hs : CanonicalReachabilityFast.satCheck C cache with
  | false =>
    have he : Entails C a b := by
      apply unsatisfiable_entails
      intro hm
      have ht := (CanonicalReachability.satCheck_correct C).mpr hm
      rw [← CanonicalReachabilityFast.satCheck_eq C cache hc, hs] at ht
      cases ht
    simp [afterPositive, hs, he]
  | true =>
    cases hw : separationExists C cache a b paths with
    | true => simp [afterPositive, hs, hw, separationExists_sound C cache hc a b paths hw]
    | false => simpa [afterPositive, hs, hw] using
        ReferenceCheck.raw_correct C a b

def normalizedWithPaths (C : List (Constraint n)) (a b : Fin n) (paths : List Word) : Bool :=
  if positiveCheck C a b then true
  else afterPositive C (CanonicalReachabilityFast.prepare (CanonicalReachability.systemOf C)) a b paths

theorem normalizedWithPaths_correct (C : List (Constraint n)) (a b : Fin n) (paths : List Word) :
    normalizedWithPaths C a b paths = true ↔ Entails C a b := by
  cases h : positiveCheck C a b with
  | true => simp [normalizedWithPaths, h, positiveCheck_sound C a b h]
  | false => simpa [normalizedWithPaths, h] using
      afterPositive_correct C _ (CanonicalReachabilityFast.prepare_correct _) a b paths

def entailsCheck (G : Input n) (s t : Expr n) : Bool :=
  normalizedWithPaths (normalized G s t)
    ((naming G s t).ref s) ((naming G s t).ref t) (candidatePaths G s t)

theorem entailsCheck_correct (G : Input n) (s t : Expr n) :
    entailsCheck G s t = true ↔ ExprEntails G s t := by
  rw [entailsCheck, normalizedWithPaths_correct]
  exact (normalize_entails_iff G s t).symm

end Subtail.FP.Fast

namespace Subtail.FP.Top
open TreeSemantics
open ExplicitTopDecision (Expr Input compile system restrict_family compile_iff
  eval_project family paired_iff full)
open ExplicitTopDualProjection (PositiveEntails PositiveSatisfiable)
variable {n : Nat}

def check (G : Input n) (neg : Bool) (s t : Expr n) : Bool :=
  Fast.entailsCheck (compile G neg) (ExplicitTopDecision.project neg s) (ExplicitTopDecision.project neg t)

theorem check_correct (G : Input n) (neg : Bool) (s t : Expr n) :
    check G neg s t = true ↔ PositiveEntails (system G neg) s t := by
  rw [check, Fast.entailsCheck_correct]
  constructor
  · intro he A M
    obtain ⟨ρ, rfl⟩ := restrict_family M
    let η : Valuation (n+1) := Fin.cases full ρ
    have h : η 0 = full := rfl
    have hm := he η ((compile_iff G neg η).mpr ⟨h, by simpa [η] using M⟩)
    rw [eval_project neg η h, eval_project neg η h] at hm
    simpa [η, family, Below, ExplicitTopDualProjection.Included] using hm
  · intro he ρ hm
    obtain ⟨h, M⟩ := (compile_iff G neg ρ).mp hm
    rw [eval_project neg ρ h, eval_project neg ρ h]
    exact he _ M

/-- The root of a product can never be below bottom. In the negative
projection the empty language is the translation of top. -/
def unsat (G : Input n) (neg : Bool) : Bool :=
  let z : Expr n := if neg then .top else .bot
  check G neg (.prod z z) z

theorem unsat_correct (G : Input n) (neg : Bool) :
    unsat G neg = true ↔ ¬ PositiveSatisfiable (system G neg) := by
  rw [unsat, check_correct]
  constructor
  · rintro he ⟨A, M⟩
    let z : Expr n := if neg then .top else .bot
    exact M.bot (x := z) rfl [] (he A M [] (M.prodRoot (x := .prod z z) (l := z) (r := z) rfl))
  · exact fun h A M => False.elim (h ⟨A,M⟩)

def entailsCheck (G : Input n) (s t : Expr n) : Bool :=
  unsat G false || unsat G true || (check G false s t && check G true t s)

theorem entailsCheck_correct (G : Input n) (s t : Expr n) :
    entailsCheck G s t = true ↔ TLCA16.Entails G s t := by
  rw [TLCA16.entails_iff, paired_iff, ExplicitTopDualProjection.entails_iff_projections]
  simp only [entailsCheck, Bool.or_eq_true, Bool.and_eq_true, unsat_correct,
    check_correct, or_assoc]
  rfl

end Subtail.FP.Top

namespace Subtail.FP

/-- Equality follows independently of runtime tests, for every terminal instance. -/
theorem same_terminal (I : Instance k) (ht : TerminalRank.TerminalFinals I) :
    terminal I = RankQueryDecision.terminalWitnessCheck I := by
  apply Bool.eq_iff_iff.mpr
  rw [terminal_correct I ht, RankQueryDecision.terminalWitnessCheck_correct I ht]

theorem same_core (G : ExpressionNormalization.Input n) (s t : ExpressionNormalization.Expr n) :
    ReferenceCheck.entailsCheck G s t = EntailmentDecision.entailsCheck G s t := by
  apply Bool.eq_iff_iff.mpr
  rw [ReferenceCheck.entailsCheck_correct, EntailmentDecision.entailsCheck_correct]

theorem same_top (G : ExplicitTopDecision.Input n) (s t : ExplicitTopDecision.Expr n) :
    Top.entailsCheck G s t = ExplicitTopDecision.entailsCheck G s t := by
  apply Bool.eq_iff_iff.mpr
  rw [Top.entailsCheck_correct, TLCA16.entailsCheck_correct]

end Subtail.FP
