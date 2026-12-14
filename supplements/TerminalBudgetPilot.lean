import Subtail.TerminalRealization
import Subtail.SummaryAutomaton
import Subtail.SandwichPredicates

namespace Subtail.TerminalBudgetPilot
open TerminalRealization TreeSemantics CanonicalModel CanonicalReachability
  StackSummary StackReachability SummaryBridge SummaryAutomaton

variable {k : Nat} (I : Instance k)
local notation "M" => systemOf (constraints I)
abbrev realized := summaryInstance (constraints I) (a I.initial) (v I.initial)

@[local simp] theorem av (p q : Fin k) : a p ≠ v q := by
  simp [a, v]; omega
@[local simp] theorem va (p q : Fin k) : v p ≠ a q := (av q p).symm
@[local simp] theorem bv (p : Fin k) : b k ≠ v p := by
  simp [b, v]; omega
@[local simp] theorem ba (p : Fin k) : b k ≠ a p := by
  simp [b, a]; omega
@[local simp] theorem aa (p q : Fin k) : a p = a q ↔ p = q := by simp [a, Fin.ext_iff]
@[local simp] theorem vv (p q : Fin k) : v p = v q ↔ p = q := by simp [v, Fin.ext_iff]

variable (x y : Fin (2 * k + 1))

theorem eps : (M).eps x y = true ↔
    ∃ p q, (I.flags.get p).get q = true ∧ x = a p ∧ y = v q := by
  simp [constraints, upperClause, lowerClause]

theorem down (c : Bool) : (M).pop c x y = true ↔
    ∃ p, x = a p ∧ y = child a (step I p c) := by
  cases c <;> simp [constraints, upperClause, lowerClause]
  · exact ⟨fun ⟨_, p, h, e, _⟩ => ⟨p, h, e⟩, fun ⟨p, h, e⟩ => ⟨_, p, h, e, rfl⟩⟩
  · exact ⟨fun ⟨_, p, h, _, e⟩ => ⟨p, h, e⟩, fun ⟨p, h, e⟩ => ⟨_, p, h, rfl, e⟩⟩

theorem up (c : Bool) : (M).push c y x = true ↔
    ∃ p, I.final.get p = false ∧ x = v p ∧ y = child v (step I p c) := by
  cases c <;> simp [constraints, upperClause, lowerClause]
  · exact ⟨fun ⟨_, p, h, e, _, f⟩ => ⟨p, h, f, e⟩, fun ⟨p, h, f, e⟩ => ⟨_, p, h, e, rfl, f⟩⟩
  · exact ⟨fun ⟨_, p, h, _, e, f⟩ => ⟨p, h, f, e⟩, fun ⟨p, h, f, e⟩ => ⟨_, p, h, rfl, e, f⟩⟩

theorem denied : Denied (constraints I) x ↔
    x = b k ∨ ∃ p, I.bad.get p = true ∧ x = a p := by
  simp [Denied, constraints, upperClause, lowerClause]

theorem forced : Forced (constraints I) x ↔
    ∃ p, I.final.get p = false ∧ x = v p := by
  simp [Forced, constraints, upperClause, lowerClause]
  exact ⟨fun ⟨_, _, p, h, _, _, e⟩ => ⟨p, h, e⟩,
    fun ⟨p, h, e⟩ => ⟨_, _, p, h, rfl, rfl, e⟩⟩

/-- Neither a second nontrivial epsilon nor a matched push/pop can occur. -/
theorem bal : Balanced M x y ↔
    x = y ∨ ∃ p q, (I.flags.get p).get q = true ∧ x = a p ∧ y = v q := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | eps h => exact .inr ((eps I _ _).mp h)
    | trans _ _ l r =>
      rcases l with rfl | ⟨p, q, h, rfl, rfl⟩
      · exact r
      rcases r with rfl | ⟨s, t, _, e, _⟩
      · exact .inr ⟨p, q, h, rfl, rfl⟩
      · exact False.elim (va q s e)
    | wrap h _ g ih =>
      obtain ⟨p, _, rfl, _⟩ := (up I _ _ _).mp h
      obtain ⟨q, rfl, _⟩ := (down I _ _ _).mp g
      simp at ih
  · rintro (rfl | h)
    · exact .refl _
    · exact .eps ((eps I _ _).mpr h)

theorem danger : Danger (constraints I) x ↔ Denied (constraints I) x := by
  constructor
  · rintro ⟨d, hd, w, hw⟩
    have dis : ∀ q, d ≠ v q := by
      rcases (denied I d).mp hd with rfl | ⟨p, _, rfl⟩ <;> simp
    cases w with
    | nil =>
      simp [Pop, bal, dis] at hw
      exact hw.symm ▸ hd
    | cons c w =>
      obtain ⟨r, s, hr, hs, _⟩ := hw
      obtain ⟨q, _, rfl, _⟩ := (up I _ _ _).mp hs
      simp [bal, dis, fun q => (dis q).symm] at hr
  · exact fun h => ⟨x, h, [], Balanced.refl _⟩

variable {p q : Fin k} {w : Word}

theorem forward (h : runFrom I p w = some q) :
    Pop M (a p) w x ↔ Balanced M (a q) x := by
  induction w generalizing p with
  | nil => simp [runFrom] at h; subst p; rfl
  | cons c w ih =>
    cases e : step I p c with
    | none => simp [runFrom, e] at h
    | some r =>
      have hr : runFrom I r w = some q := by simpa [runFrom, e] using h
      rw [← ih hr]
      constructor
      · rintro ⟨s, t, hs, ht, hu⟩
        obtain ⟨j, rfl, rfl⟩ := (down I _ _ _).mp ht
        simp [bal] at hs
        subst j
        simpa [e, child] using hu
      · exact fun hu => ⟨a p, a r, .refl _, (down I _ _ _).mpr
          ⟨p, rfl, by simp [e, child]⟩, hu⟩

theorem backward (ht : TerminalFinal I) (h : runFrom I p w = some q) :
    Pop (reverse M) (v p) w x ↔ Balanced M x (v q) := by
  induction w generalizing p with
  | nil => simp [runFrom] at h; subst p; exact balanced_reverse_iff _ _ _
  | cons c w ih =>
    have nf := nonfinal_of_nonempty_run I ht (by simp) h
    cases e : step I p c with
    | none => simp [runFrom, e] at h
    | some r =>
      have hr : runFrom I r w = some q := by simpa [runFrom, e] using h
      rw [← ih hr]
      constructor
      · rintro ⟨s, t, hs, hst, hu⟩
        obtain ⟨j, _, rfl, rfl⟩ := (up I _ _ _).mp hst
        simp [bal] at hs
        subst j
        simpa [e, child] using hu
      · exact fun hu => ⟨v p, v r, .refl _, (up I _ _ _).mpr
          ⟨p, nf, rfl, by simp [e, child]⟩, hu⟩

theorem intersection (p q : Fin k) :
    (∃ m, Balanced M (a p) m ∧ Balanced M m (v q)) ↔
      (I.flags.get p).get q = true := by
  have key : Balanced M (a p) (v q) ↔ (I.flags.get p).get q = true := by
    simp [bal]
  exact ⟨fun ⟨_, l, r⟩ => key.mp (.trans l r), fun h => ⟨_, .refl _, key.mpr h⟩⟩

/-- Even bad endpoints are allowed here. The two words can be unrelated. -/
theorem summaryIntersection (ht : TerminalFinal I) {u z : Word}
    (hu : runFrom I I.initial u = some p) (hz : runFrom I I.initial z = some q) :
    (∃ m, m ∈ (summaryAt (constraints I) (a I.initial) (v I.initial) u).1 ∧
          m ∈ (summaryAt (constraints I) (a I.initial) (v I.initial) z).2) ↔
      (I.flags.get p).get q = true := by
  simp only [summaryAt, mem_popSet, forward I _ hu, backward I _ ht hz, intersection]

theorem dangerHit (p : Fin k) :
    (∃ m, Balanced M (a p) m ∧ Danger (constraints I) m) ↔ I.bad.get p = true := by
  simp only [danger, denied, bal]
  constructor
  · rintro ⟨m, hm, rfl | ⟨q, hq, rfl⟩⟩
    · simp [fun p : Fin k => (ba p).symm] at hm
    · simp at hm
      exact hm.symm ▸ hq
  · exact fun h => ⟨_, .inl rfl, .inr ⟨p, h, rfl⟩⟩

theorem conflict (ht : TerminalFinal I) (h : runFrom I I.initial w = some q) :
    ForcedConflict (constraints I) (v I.initial) w ↔ I.final.get q = false := by
  unfold ForcedConflict
  simp only [forced, backward I _ ht h]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hb⟩
    simp [bal] at hb
    exact hb ▸ hp
  · exact fun hf => ⟨_, ⟨q, hf, rfl⟩, .refl _⟩

/-- The very first missing step already hits a denial. -/
theorem failed (h : runFrom I I.initial w = some q) {c : Bool}
    (e : step I q c = none) :
    ¬ safeCheck (realized I) (some (code (constraints I) (a I.initial)
      (v I.initial) (w ++ [c]))) = true := by
  rw [realized, code_safe]
  intro hs
  apply hs.2
  refine ⟨b k, (pop_snoc_iff _ _ _ _ _).mpr ?_, (danger I _).mpr
    ((denied I _).mpr (.inl rfl))⟩
  exact ⟨a q, b k, (forward I _ h).mpr (.refl _),
    (down I _ _ _).mpr ⟨q, rfl, by simp [e, child]⟩, .refl _⟩

def AllSafe (J : Instance n) (u : Word) :=
  ∀ i, i ≤ u.length → safeCheck J (stateAt J u i) = true

theorem defined (hs : AllSafe (realized I) w) (i : Nat) (hi : i ≤ w.length) :
    ∃ r, stateAt I w i = some r := by
  induction i with
  | zero => exact ⟨I.initial, by simp [stateAt, runFrom]⟩
  | succ i ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    unfold stateAt at hr ⊢
    rw [List.take_succ_eq_append_getElem hi, runFrom_append, hr]
    cases e : step I r w[i] with
    | some s => exact ⟨s, by simp [runFrom, e]⟩
    | none =>
      have hh := hs _ hi
      rw [realized, summary_stateAt, List.take_succ_eq_append_getElem hi] at hh
      exact False.elim (failed I hr e hh)

theorem sourceDefined (hs : AllSafe I w) (i : Nat) (hi : i ≤ w.length) :
    ∃ r, stateAt I w i = some r := by
  cases e : stateAt I w i with
  | some r => exact ⟨_, rfl⟩
  | none => have := hs i hi; simp [e, safeCheck] at this

theorem safeAt (ht : TerminalFinal I) {i : Nat} (h : stateAt I w i = some q) :
    safeCheck (realized I) (stateAt (realized I) w i) = true ↔
    safeCheck I (stateAt I w i) = true := by
  rw [realized, summary_stateAt, code_safe, h]
  unfold stateAt at h
  simp only [realization_satisfiable I ht, true_and, forward I _ h, dangerHit, safeCheck]
  simp

theorem safety (ht : TerminalFinal I) (u : Word) :
    AllSafe (realized I) u ↔ AllSafe I u := by
  constructor
  · intro hs i hi
    obtain ⟨_, h⟩ := defined I hs i hi
    exact (safeAt I ht h).mp (hs i hi)
  · intro hs i hi
    obtain ⟨_, h⟩ := sourceDefined I hs i hi
    exact (safeAt I ht h).mpr (hs i hi)

theorem admissible (ht : TerminalFinal I) (u : Word) :
    Admissible (realized I) u ↔ Admissible I u := by
  change (AllSafe (realized I) u ∧ _) ↔ (AllSafe I u ∧ _)
  rw [safety I ht]
  apply and_congr_right
  intro hs
  obtain ⟨q, h⟩ := sourceDefined I hs _ (Nat.le_refl _)
  rw [realized, summary_stateAt, code_final, h]
  unfold stateAt at h
  simp [conflict I ht (w := u) (q := q) (by simpa using h), finalCheck]

theorem flags (ht : TerminalFinal I) (hs : AllSafe I w)
    {i j : Nat} (hi : i ≤ w.length) (hj : j ≤ w.length) :
    unflaggedCheck (realized I) (stateAt (realized I) w i) (stateAt (realized I) w j) = true ↔
    unflaggedCheck I (stateAt I w i) (stateAt I w j) = true := by
  obtain ⟨p, hp⟩ := sourceDefined I hs i hi
  obtain ⟨q, hq⟩ := sourceDefined I hs j hj
  rw [realized, summary_stateAt, summary_stateAt, code_unflagged, hp, hq]
  unfold stateAt at hp hq
  simp only [forward I _ hp, backward I _ ht hq, intersection, unflaggedCheck]
  simp

theorem necessary (ht : TerminalFinal I) (u : Word) (L D : Nat) :
    Necessary (realized I) u L D ↔ Necessary I u L D := by
  unfold Necessary
  rw [admissible I ht]
  apply and_congr_right
  intro ha
  constructor <;> intro h j hj i hi hag hb
  · exact (flags I ht ha.1 (Nat.le_trans hi hj) hj).mp (h j hj i hi hag hb)
  · exact (flags I ht ha.1 (Nat.le_trans hi hj) hj).mpr (h j hj i hi hag hb)

theorem sufficient (ht : TerminalFinal I) (u : Word) (L D : Nat) :
    Sufficient (realized I) u L D ↔ Sufficient I u L D := by
  simp only [Sufficient, necessary I ht]

def Successful (J : Instance n) (t : Nat) :=
  ∃ u L D, L + D = t ∧ Sufficient J u L D

def Minimum (J : Instance n) (t : Nat) :=
  Successful J t ∧ ∀ s, Successful J s → t ≤ s

theorem successful (ht : TerminalFinal I) (t : Nat) :
    Successful (realized I) t ↔ Successful I t := by
  simp only [Successful, sufficient I ht]

theorem minimum (ht : TerminalFinal I) (t : Nat) :
    Minimum (realized I) t ↔ Minimum I t := by
  simp only [Minimum, successful I ht]

theorem minimum_eq (ht : TerminalFinal I) {s t : Nat}
    (hs : Minimum I s) (ht' : Minimum (realized I) t) : s = t :=
  Nat.le_antisymm (hs.2 t ((successful I ht t).mp ht'.1))
    (ht'.2 s ((successful I ht s).mpr hs.1))

theorem commonMinimum (ht : TerminalFinal I) :
    (∃ u, Witness I u) ↔ ∃ t, Minimum I t ∧ Minimum (realized I) t := by
  constructor
  · rintro ⟨u, hu⟩
    have aux : ∀ t, Successful I t → ∃ s, Minimum I s := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro h
        by_cases e : ∃ s, s < t ∧ Successful I s
        · obtain ⟨s, lt, hs⟩ := e
          exact ih s lt hs
        · exact ⟨t, h, fun s hs => Nat.le_of_not_gt fun lt => e ⟨s, lt, hs⟩⟩
    obtain ⟨s, h⟩ := aux _ ⟨u, _, _, rfl, witness_implies_sufficient_lrs I u hu⟩
    exact ⟨s, h, (minimum I ht s).mpr h⟩
  · rintro ⟨_, ⟨⟨u, L, D, _, h⟩, _⟩, _⟩
    exact ⟨u, sufficient_implies_witness I u L D h⟩

/-- The reversed loop uses labels at n-m and n-b, in that order. -/
def ReverseNecessary (u : Word) (L D : Nat) :=
  Admissible I u ∧ ∀ m, m ≤ u.length → ∀ d, d ≤ m →
    (d ≤ L ∨ m - d ≤ D) → (u.reverse.drop (m - d)).take d = u.reverse.take d →
    unflaggedCheck I (stateAt I u (u.length - m)) (stateAt I u (u.length - d)) = true

theorem reversed (u : Word) (L D : Nat) :
    Necessary I u L D ↔ ReverseNecessary I u L D := by
  unfold Necessary ReverseNecessary
  apply and_congr_right'
  constructor
  · intro h m hm d hd hb he
    apply h _ (by omega) _ (by omega) _ (by omega)
    apply (reverse_occurrence_iff u (t := u.length - m) (h := d) (by omega)).mpr
    rwa [show u.length - d - (u.length - m) = m - d by omega]
  · intro h j hj i hi ha hb
    have he := (reverse_occurrence_iff u (t := i) (h := u.length - j) (by omega)).mp
      (by rwa [Nat.sub_sub_self hj])
    have hh := h (u.length - i) (by omega) (u.length - j) (by omega) (by omega)
      (by rwa [show u.length - i - (u.length - j) = u.length - (u.length - j) - i by omega])
    rwa [Nat.sub_sub_self (by omega : i ≤ u.length), Nat.sub_sub_self hj] at hh

theorem reverseBudgets (ht : TerminalFinal I) (u : Word) (L D : Nat) :
    (ReverseNecessary (realized I) u L D ↔ Necessary I u L D) ∧
    ((ReverseNecessary (realized I) u L D ∧ ReverseSuffixBound u L D) ↔
      Sufficient I u L D) := by
  rw [← reversed, ← suffixBound_iff_reverseSuffixBound, necessary I ht]
  exact ⟨Iff.rfl, Iff.rfl⟩

end Subtail.TerminalBudgetPilot
