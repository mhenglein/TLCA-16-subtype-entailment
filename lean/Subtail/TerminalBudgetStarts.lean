import Subtail.TerminalBudgetPilot

/-!
C030 with multiple starts. Choosing a single run and separating all starts
in one valuation are different requirements. All queries below reuse the
same clauses. See notes/2026-12-15-c030-budgets.md for the construction.
-/
namespace Subtail.TerminalBudgetStarts
open TerminalRealization TerminalBudgetPilot TreeSemantics SummaryAutomaton
  CanonicalModel CanonicalReachability

variable {k : Nat} (I : Instance k) (S : Fin k → Prop)

/-- Only the initial state changes. In particular the clause list is identical. -/
def start (p : Fin k) : Instance k := { I with initial := p }

abbrev pair (p q : Fin k) := summaryInstance (constraints I) (a p) (v q)

/-- One may choose a start, then use that same start at every cut. -/
theorem chooseStart (ht : TerminalFinal I) (w : Word) (L D : Nat) :
    ((∃ p, S p ∧ Necessary (start I p) w L D) ↔
      ∃ p, S p ∧ Necessary (pair I p p) w L D) ∧
    ((∃ p, S p ∧ Sufficient (start I p) w L D) ↔
      ∃ p, S p ∧ Sufficient (pair I p p) w L D) := by
  constructor
  · exact exists_congr fun p => and_congr_right fun _ =>
      (necessary (start I p) ht w L D).symm
  · exact exists_congr fun p => and_congr_right fun _ =>
      (sufficient (start I p) ht w L D).symm

/-- One word and one split for all starts. Even equal cuts may involve
different states. The flag direction is from the earlier to the later cut. -/
def JointNecessary (w : Word) (L D : Nat) : Prop :=
  (∀ p : Subtype S, Admissible (start I p) w) ∧
  ∀ p q : Subtype S, ∀ j, j ≤ w.length → ∀ i, i ≤ j → Agrees w i j →
    (w.length - j ≤ L ∨ j - i ≤ D) →
    unflaggedCheck I (stateAt (start I p) w i) (stateAt (start I q) w j) = true

def JointSufficient (w : Word) (L D : Nat) : Prop :=
  JointNecessary I S w L D ∧ SuffixBound w L D

/-- Safety reads only the left start. Finality reads only the right. -/
private theorem pairAdmissible (ht : TerminalFinal I) {w : Word} {p q : Fin k}
    (hp : Admissible (start I p) w) (hq : Admissible (start I q) w) :
    Admissible (pair I p q) w := by
  have lp : Admissible (pair I p p) w := (admissible (start I p) ht w).mpr hp
  have rq : Admissible (pair I q q) w := (admissible (start I q) ht w).mpr hq
  constructor
  · intro i hi
    simpa only [pair, summary_stateAt, code_safe] using lp.1 i hi
  · simpa only [pair, summary_stateAt, code_final] using rq.2

private theorem run_start (p r : Fin k) (w : Word) :
    runFrom (start I p) r w = runFrom I r w := by
  induction w generalizing r with
  | nil => rfl
  | cons c w ih =>
    simp only [runFrom, ih]
    rfl

private theorem pairFlag (ht : TerminalFinal I) {w : Word} {p q : Fin k}
    (hp : Admissible (start I p) w) (hq : Admissible (start I q) w)
    {i j : Nat} (hi : i ≤ w.length) (hj : j ≤ w.length) :
    unflaggedCheck (pair I p q) (stateAt (pair I p q) w i)
      (stateAt (pair I p q) w j) = true ↔
    unflaggedCheck I (stateAt (start I p) w i) (stateAt (start I q) w j) = true := by
  obtain ⟨r, hr⟩ := sourceDefined (start I p) hp.1 i hi
  obtain ⟨s, hs⟩ := sourceDefined (start I q) hq.1 j hj
  rw [pair, summary_stateAt, summary_stateAt, code_unflagged, hr, hs]
  simp only [stateAt, run_start] at hr hs
  change runFrom I p (w.take i) = some r at hr
  change runFrom I q (w.take j) = some s at hs
  simp only [forward I _ hr, backward I _ ht hs, intersection, unflaggedCheck]
  simp

theorem jointNecessary (ht : TerminalFinal I) (w : Word) (L D : Nat) :
    JointNecessary I S w L D ↔ ∀ p q : Subtype S, Necessary (pair I p q) w L D := by
  constructor
  · rintro ⟨ha, hf⟩ p q
    refine ⟨pairAdmissible I ht (ha p) (ha q), ?_⟩
    intro j hj i hi hag hb
    exact (pairFlag I ht (ha p) (ha q) (Nat.le_trans hi hj) hj).mpr (hf p q j hj i hi hag hb)
  · intro h
    have ha : ∀ p : Subtype S, Admissible (start I p) w :=
      fun p => (admissible (start I p) ht w).mp (h p p).1
    refine ⟨ha, ?_⟩
    intro p q j hj i hi hag hb
    exact (pairFlag I ht (ha p) (ha q) (Nat.le_trans hi hj) hj).mp ((h p q).2 j hj i hi hag hb)

theorem jointSufficient (ht : TerminalFinal I) (hne : Nonempty (Subtype S))
    (w : Word) (L D : Nat) :
    JointSufficient I S w L D ↔ ∀ p q : Subtype S, Sufficient (pair I p q) w L D := by
  rw [JointSufficient, jointNecessary I S ht]
  obtain ⟨p⟩ := hne
  exact ⟨fun h i j => ⟨h.1 i j, h.2⟩, fun h => ⟨fun i j => (h i j).1, (h p p).2⟩⟩

/-- These are the original clauses on 2k+1 variables. The valuation and
address are shared, even for runs from different starts. -/
def SeparatesAll (w : Word) : Prop :=
  ∃ ρ, Models (constraints I) ρ ∧
    ∀ p : Subtype S, (ρ (a p.val)).nodes w ∧ ¬ (ρ (v p.val)).nodes w

private def unionVal {ι : Type} (V : ι → Valuation n) : Valuation n :=
  fun q => ⟨fun x => ∃ i, (V i q).nodes x, by
    rintro u t ⟨i, h⟩
    exact ⟨i, (V i q).closed u t h⟩⟩

/-- A nonempty union preserves the four normalized forms. A lower product
needs a root even when neither child contains any address. -/
private theorem unionModels {ι : Type} (hne : Nonempty ι) {C : List (Constraint n)}
    {V : ι → Valuation n} (h : ∀ i, Models C (V i)) : Models C (unionVal V) := by
  intro c hc
  cases c with
  | leq x y =>
    rintro w ⟨i, hi⟩
    exact ⟨i, h i _ hc w hi⟩
  | denial x =>
    rintro w ⟨i, hi⟩
    exact h i _ hc w hi
  | upper x l r =>
    rintro w ⟨i, hi⟩
    have sub : ∀ q, Below (V i q) (unionVal V q) := fun _ _ hx => ⟨i, hx⟩
    exact product_mono (sub l) (sub r) w (h i _ hc w hi)
  | lower l r x =>
    intro w hw
    cases w with
    | nil =>
      obtain ⟨i⟩ := hne
      exact ⟨i, h i _ hc [] trivial⟩
    | cons c w =>
      cases c <;> obtain ⟨i, hi⟩ := hw
      · exact ⟨i, h i _ hc (false :: w) hi⟩
      · exact ⟨i, h i _ hc (true :: w) hi⟩

/-- No compatibility assumption is hidden here. Each right-hand exclusion
holds for every left canonical valuation before taking their union. -/
theorem pairWitnesses (hne : Nonempty (Subtype S)) (w : Word) :
    (∀ p q : Subtype S, Witness (pair I p q) w) ↔ SeparatesAll I S w := by
  constructor
  · intro hw
    have hc (p q : Subtype S) :=
      (separationCheck_correct _ _ _ _).mp ((witness_iff_separation _ _ _ _).mp (hw p q))
    let V := fun p : Subtype S => canonical (constraints I) (a p.val) w
    have hm (p : Subtype S) : Models (constraints I) (V p) :=
      closure_models (pathSeeds_closed _ _ _) (pathSeeds_roots _ _ _) (hc p p).1
    refine ⟨unionVal V, unionModels hne hm, fun q =>
      ⟨⟨q, canonical_contains _ _ _⟩, ?_⟩⟩
    rintro ⟨p, hp⟩
    exact (hc p q).2 hp
  · rintro ⟨ρ, hm, hs⟩ p q
    apply (witness_iff_separation _ _ _ _).mpr
    exact (separationCheck_iff_countermodel _ _ _ _).mpr ⟨ρ, hm, (hs p).1, (hs q).2⟩

/-- Taking L equal to the length checks all agreements, including empty suffixes. -/
theorem jointWitness (ht : TerminalFinal I) (hne : Nonempty (Subtype S)) (w : Word) :
    JointNecessary I S w w.length 0 ↔ SeparatesAll I S w := by
  rw [jointNecessary I S ht, ← pairWitnesses I S hne]
  exact ⟨fun h p q => sufficient_implies_witness _ _ _ _ ⟨h p q, .inl (Nat.le_refl _)⟩,
    fun h p q => witness_implies_necessary _ _ _ _ (h p q)⟩

/-- All runs and all queries must use one word and the same split. -/
def LeastTotal (P : Word → Nat → Nat → Prop) (t : Nat) : Prop :=
  (∃ w L D, L + D = t ∧ P w L D) ∧ ∀ w L D, P w L D → t ≤ L + D

def PairSufficient (w : Word) (L D : Nat) : Prop :=
  ∀ p q : Subtype S, Sufficient (pair I p q) w L D

theorem jointMinimum (ht : TerminalFinal I) (hne : Nonempty (Subtype S)) (t : Nat) :
    LeastTotal (JointSufficient I S) t ↔ LeastTotal (PairSufficient I S) t := by
  simp only [LeastTotal, PairSufficient, jointSufficient I S ht hne]

theorem jointCommonMinimum (ht : TerminalFinal I) (hne : Nonempty (Subtype S)) :
    (∃ w, SeparatesAll I S w) ↔
      ∃ t, LeastTotal (JointSufficient I S) t ∧ LeastTotal (PairSufficient I S) t := by
  constructor
  · rintro ⟨w, hw⟩
    have least : ∀ t, (∃ u L D, L + D = t ∧ JointSufficient I S u L D) →
        ∃ s, LeastTotal (JointSufficient I S) s := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro h
        by_cases smaller : ∃ u L D, L + D < t ∧ JointSufficient I S u L D
        · obtain ⟨u, L, D, lt, hu⟩ := smaller
          exact ih _ lt ⟨u, L, D, rfl, hu⟩
        · exact ⟨t, h, fun u L D hu =>
            Nat.le_of_not_gt fun lt => smaller ⟨u, L, D, lt, hu⟩⟩
    have hs := (jointWitness I S ht hne w).mpr hw
    obtain ⟨t, h⟩ := least _ ⟨w, w.length, 0, rfl, hs, .inl (Nat.le_refl _)⟩
    exact ⟨t, h, (jointMinimum I S ht hne t).mp h⟩
  · rintro ⟨_, _, ⟨⟨w, L, D, _, h⟩, _⟩⟩
    exact ⟨w, (pairWitnesses I S hne w).mp fun p q =>
      sufficient_implies_witness _ w L D (h p q)⟩

end Subtail.TerminalBudgetStarts
