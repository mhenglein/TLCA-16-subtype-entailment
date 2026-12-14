import Subtail.FiniteTreeDecision
import Subtail.TerminalRealizationModel

/-!
# Witness bounds for issue 70

This optional module works with the existing binary summary and witness predicates.
It does not change the decision algorithm. The complexity arguments combining
these results with block compression and tiling are ordinary proofs.
-/

namespace Subtail.Complexity70

open TreeSemantics CanonicalReachability StackSummary StackReachability
  SummaryBridge SummaryAutomaton TerminalRank AbsorbingTerminal
  FiniteTreeReduction FiniteTreeDecision

variable {n : Nat} {C : List (Constraint n)} {a b : Fin n} {w : Word}

/-! ## A bound in controls, before the subset construction -/

private theorem split_pop {M : System n} {p q : Fin n} {u v : Word}
    (h : Pop M p (u ++ v) q) : ∃ r, Pop M p u r ∧ Pop M r v q := by
  induction u generalizing p with
  | nil => exact ⟨p, Balanced.refl _, h⟩
  | cons x u ih =>
    obtain ⟨r, s, hb, he, ht⟩ := h
    obtain ⟨m, h₁, h₂⟩ := ih ht
    exact ⟨m, ⟨r, s, hb, he, h₁⟩, h₂⟩

/-- From a final summary the next column is empty. At a terminal witness
both letters must therefore fail by denial, even when diagonal flags exist. -/
theorem terminal_denial (hw : Witness (terminalize (summaryInstance C a b)) w)
    (x : Bool) : ∃ r, Pop (systemOf C) a (w ++ [x]) r ∧ Danger C r := by
  let I := summaryInstance C a b
  have h := terminalize_witness_to_original I hw
  have hs := ((witness_iff_conditions C a b w).mp h).1
  have he := stateAt_terminalize_to_original_safeJ I
    (witness_safeCut _ hw) _ (Nat.le_refl w.length)
  rw [summary_stateAt, List.take_length] at he
  have hf := hw.2.1
  rw [← he] at hf
  have ht : terminalFinal I (code C a b w) = true := by
    simpa only [finalCheck, terminalize, AbsorbingTerminal.vector_get_ofFn] using hf
  have hc := (summary_absorbs C a b _ x (terminalFinal_original I ht)).2
  rw [advance_code] at hc
  have hn := (terminalize_terminal I) _ hf x
  rw [terminalize_step] at hn
  apply Classical.byContradiction
  intro hno
  have hgood := (code_safe C a b (w ++ [x])).mpr ⟨hs, hno⟩
  have hy : safeState I (code C a b (w ++ [x])) = true :=
    (safeState_iff _ _).mpr ⟨by simpa [Subtail.safeCheck, I] using hgood, hc _⟩
  have hold : safeState I (code C a b w) = true := by
    simp only [terminalFinal, Bool.and_eq_true] at ht
    exact ht.1.1.2
  have hx := terminalStep_eq I (a := x) hold hy
    (by rw [summary_step, advance_code])
  rw [hn] at hx
  contradiction

/-- Every suffix of a terminal witness has at most n borders, counting
the empty and full borders. No determinization factor occurs in this bound. -/
theorem terminal_borders (hw : Witness (terminalize (summaryInstance C a b)) w)
    (s : Nat) : (borderLengths (w.drop s)).length ≤ n := by
  classical
  let u := w.drop s
  let left (j : Nat) := w.take s ++ u.take (u.length - j)
  let bit (j : Nat) := u[j]?.getD false
  have split (j : Nat) (hj : j ∈ borderLengths u) : left j ++ u.take j = w := by
    dsimp only [left]
    rw [List.append_assoc, (mem_borderLengths.mp hj).2, List.take_append_drop]
    exact List.take_append_drop s w
  have get (j : Nat) : ∃ m : Fin n, j ∈ borderLengths u →
      Pop (systemOf C) a (left j) m ∧
        ∃ r, Pop (systemOf C) m (u.take j ++ [bit j]) r ∧ Danger C r := by
    by_cases hj : j ∈ borderLengths u
    · obtain ⟨r, hp, hd⟩ := terminal_denial hw (bit j)
      rw [← split j hj, List.append_assoc] at hp
      obtain ⟨m, hm, hmr⟩ := split_pop hp
      exact ⟨m, fun _ => ⟨hm, r, hmr, hd⟩⟩
    · exact ⟨a, fun h => (hj h).elim⟩
  let f := fun j => Classical.choose (get j)
  have spec (j : Nat) := Classical.choose_spec (get j)
  have sep (i j : Nat) (hi : i ∈ borderLengths u) (hj : j ∈ borderLengths u)
      (hlt : i < j) : f i ≠ f j := by
    intro he
    have hiu := Nat.lt_of_lt_of_le hlt (mem_borderLengths.mp hj).1
    obtain ⟨r, hr, hd⟩ := (spec i hi).2
    have hm : Pop (systemOf C) a (left j) (f i) := he.symm ▸ (spec j hj).1
    have hp := pop_append hm hr
    have ht : u.take i ++ [bit i] = u.take (i+1) := by
      simp only [bit, List.getElem?_eq_getElem hiu, Option.getD_some,
        List.take_succ_eq_append_getElem hiu]
    rw [ht] at hp
    have hpre : u.take (i+1) <+: u.take j := by
      simpa only [List.take_take, Nat.min_eq_left hlt] using List.take_prefix (i+1) (u.take j)
    have hpre' : left j ++ u.take (i+1) <+: w := by
      obtain ⟨z, hz⟩ := hpre
      exact ⟨z, by rw [List.append_assoc, hz, split j hj]⟩
    have hu := ((witness_iff_conditions C a b w).mp
      (terminalize_witness_to_original _ hw)).2.1
    apply hu
    exact ⟨_, hpre'.length_le, r, by rw [← List.prefix_iff_eq_take.mp hpre']; exact hp, hd⟩
  have hd := map_nodup_of_injective_on f (borderLengths u)
    (List.Pairwise.filter _ List.nodup_range) (by
      intro i hi j hj h
      by_cases hlt : i < j
      · exact (sep i j hi hj hlt h).elim
      by_cases hgt : j < i
      · exact (sep j i hj hi hgt h.symm).elim
      omega)
  simpa using hd.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)

/-! ## A finite memory for prefixes after the last possible target cut -/

private theorem reverse_bound (hg : growthCheck (systemOf C) = false)
    {p q : Fin n} {v : Word} (h : Pop (reverse (systemOf C)) p v q) : v.length < n :=
  PopAcyclic.pop_length_lt_of_no_nonempty_loop _
    (growthCheck_false_no_loop _ hg) h

/-- To extend an existing comparison across a join, only the trailing
j-i letters of the prefix have to be compared with the new data. -/
theorem agrees_join {u t : Word} {i j : Nat} (hi : i ≤ j) (hj : j ≤ u.length) :
    Agrees (u ++ t) i j ↔ Agrees u i j ∧
      t <+: u.drop (u.length - (j-i)) ++ t := by
  by_cases h : Agrees u i j
  · have he : u.drop i = u.drop j ++ u.drop (u.length - (j-i)) := by
      have hp := List.prefix_iff_eq_take.mp h
      have he := List.take_append_drop (u.drop j).length (u.drop i)
      rw [← hp, List.drop_drop, List.length_drop, show i + (u.length - j) =
        u.length - (j-i) by omega] at he
      exact he.symm
    rw [and_iff_right h]
    unfold Agrees
    rw [List.drop_append_of_le_length hj, List.drop_append_of_le_length (Nat.le_trans hi hj),
      he, List.append_assoc, List.prefix_append_right_inj]
  · exact iff_of_false (fun ht => h (agrees_append_left hi hj ht)) (fun ht => h ht.1)

private abbrev Test (n : Nat) := Fin n ⊕ Fin n ⊕ (Fin n × Fin n)

private def tests (n : Nat) : List (Test n) :=
  (List.finRange n).map Sum.inl ++
  (List.finRange n).map (fun i => .inr (.inl i)) ++
  (pairs n).map (fun ij => .inr (.inr ij))

private theorem test_mem (t : Test n) : t ∈ tests n := by
  rcases t with i | (i | ⟨i,j⟩) <;> simp [tests]

private theorem tests_length (n : Nat) : (tests n).length = n+n+n*n := by
  have aux (l : List (Fin n)) :
      (l.flatMap fun i => (List.finRange n).map fun j => (i,j)).length = l.length*n := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simp [tests, pairs, aux, Nat.add_assoc]

private theorem subsets_length {α : Type} (l : List α) :
    (subsets l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [subsets, ih, Nat.pow_succ, Nat.mul_two]

private def probe (C : List (Constraint n)) (a : Fin n) (u : Word) : Test n → Bool
  | .inl p => popCheck (systemOf C) a u p
  | .inr (.inl i) => ((u.drop (u.length - n))[i.val]?).getD false
  | .inr (.inr (i,j)) => (u.drop j.val).isPrefixOf (u.drop i.val)

private def memory (C : List (Constraint n)) (a : Fin n) (u : Word) :=
  (tests n).filter (probe C a u)

private theorem same_probe {u v : Word} (he : memory C a u = memory C a v)
    (t : Test n) : probe C a u t = probe C a v t := by
  have hm : t ∈ memory C a u ↔ t ∈ memory C a v := by rw [he]
  exact Bool.eq_iff_iff.mpr (by simpa only [memory, List.mem_filter, test_mem, true_and] using hm)

private theorem same_trailing {u v : Word} (hu : n ≤ u.length) (hv : n ≤ v.length)
    (he : memory C a u = memory C a v) {d : Nat} (hd : d ≤ n) :
    u.drop (u.length - d) = v.drop (v.length - d) := by
  have ht : u.drop (u.length - n) = v.drop (v.length - n) := by
    apply List.ext_getElem
    · simp only [List.length_drop]; omega
    intro i hi hi'
    have h : i < n := by simp only [List.length_drop] at hi; omega
    simpa only [probe, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
      Option.getD_some] using same_probe he (.inr (.inl ⟨i, h⟩))
  have h := congrArg (List.drop (n-d)) ht
  rw [List.drop_drop, List.drop_drop, show u.length - n + (n-d) = u.length - d by omega,
    show v.length - n + (n-d) = v.length - d by omega] at h
  exact h

/-- Deleting between equal memories preserves all remaining comparisons
in the required direction. This includes possible matches across the splice. -/
private theorem splice {u v t : Word} (hg : growthCheck (systemOf C) = false)
    (hu : n ≤ u.length) (huv : u <+: v) (he : memory C a u = memory C a v)
    (hw : Witness (summaryInstance C a b) (v ++ t)) :
    Witness (summaryInstance C a b) (u ++ t) := by
  have huvlen := huv.length_le
  have hv := Nat.le_trans hu huvlen
  rw [witness_iff_conditions] at hw ⊢
  refine ⟨hw.1, ?_, ?_, ?_⟩
  · rintro ⟨i, hi, p, hp, hd⟩
    apply hw.2.1
    by_cases h : i ≤ u.length
    · refine ⟨i, by simp; omega, p, ?_, hd⟩
      rw [List.take_append_of_le_length h] at hp
      rw [List.take_append_of_le_length (Nat.le_trans h huvlen), ← prefix_take_eq huv h]
      exact hp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
      rw [List.take_add, List.take_left, List.drop_left] at hp
      obtain ⟨m, hm, hr⟩ := split_pop hp
      have hm' : Pop (systemOf C) a v m := by
        rw [← popCheck_correct, ← show popCheck (systemOf C) a u m =
          popCheck (systemOf C) a v m from same_probe he (.inl m), popCheck_correct]
        exact hm
      refine ⟨v.length + j, by simp at hi ⊢; omega, p, ?_, hd⟩
      rw [List.take_add, List.take_left, List.drop_left]
      exact pop_append hm' hr
  · rintro ⟨_, _, hp⟩
    have := reverse_bound hg hp
    simp only [List.length_append] at this
    omega
  · rintro ⟨i,j,hj,hi,hag,m,hp,hr⟩
    have hjn : j < n := by
      have := reverse_bound hg hr
      simp only [List.length_take, Nat.min_eq_left hj] at this
      exact this
    have hju := Nat.le_trans (Nat.le_of_lt hjn) hu
    have hjv := Nat.le_trans hju huvlen
    have h0 : Agrees u i j ↔ Agrees v i j := by
      have h := same_probe he (.inr (.inr (⟨i, by omega⟩, ⟨j,hjn⟩)))
      simpa only [probe, List.isPrefixOf_iff_prefix, Agrees] using Bool.eq_iff_iff.mp h
    rw [agrees_join hi hju, h0, same_trailing hu hv he (d := j-i) (by omega),
        ← agrees_join hi hjv] at hag
    apply hw.2.2.2
    refine ⟨i, j, by simp; omega, hi, hag, m, ?_, ?_⟩
    · rwa [List.take_append_of_le_length (Nat.le_trans hi hjv),
           ← prefix_take_eq huv (Nat.le_trans hi hju), ← List.take_append_of_le_length
           (l₂ := t) (Nat.le_trans hi hju)]
    · rwa [List.take_append_of_le_length hjv,
           ← prefix_take_eq huv hju, ← List.take_append_of_le_length (l₂ := t) hju]

/-- Recording n forward membership bits, n trailing bits and n² comparison
bits suffices for a length bound. The proof never assumes a shortest word
is itself short enough to write out in polynomial time. -/
theorem finite_length (hg : growthCheck (systemOf C) = false)
    (hw : Witness (summaryInstance C a b) w)
    (hmin : ∀ v, Witness (summaryInstance C a b) v → w.length ≤ v.length) :
    w.length < n + 2^(n+n+n*n) := by
  let key (i : Nat) := memory C a (w.take i)
  have inj (i j : Nat) (hi : n ≤ i) (hij : i < j) (hj : j ≤ w.length)
      (he : key i = key j) : False := by
    have hu : n ≤ (w.take i).length := by simp; omega
    have hp : w.take i <+: w.take j := by
      simpa only [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)] using
        List.take_prefix i (w.take j)
    have hw' : Witness (summaryInstance C a b) (w.take j ++ w.drop j) := by
      simpa only [List.take_append_drop] using hw
    have h := hmin _ (splice hg hu hp he hw')
    simp only [List.length_append, List.length_take, List.length_drop] at h
    omega
  let cuts := List.range' n (w.length+1-n)
  have nodup := map_nodup_of_injective_on key cuts (List.nodup_range' 1) (by
    intro i hi j hj he
    simp only [cuts, List.mem_range', Nat.one_mul] at hi hj
    obtain ⟨x, hx, hxi⟩ := hi
    obtain ⟨y, hy, hyj⟩ := hj
    by_cases h : i < j
    · exact (inj i j (by omega) h (by omega) he).elim
    by_cases h' : j < i
    · exact (inj j i (by omega) h' (by omega) he.symm).elim
    omega)
  have h := nodup.length_le_of_subset (l₂ := subsets (tests n)) (by
    intro m hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact filter_mem_subsets _ _)
  simp only [List.length_map, cuts, List.length_range', subsets_length, tests_length] at h
  omega

/-- A long shortest witness has a periodic prefix through the penultimate
letter. The final bit breaks the comparison. The target j is strictly
below the number of normalized controls. -/
def ShortDescription (n : Nat) (w : Word) : Prop :=
  w.length < n + 2^(n+n+n*n) ∧
    (w.length ≤ n ∨ ∃ v x i j, w = v ++ [x] ∧ i < j ∧ j < n ∧
      j ≤ v.length ∧ Agrees v i j ∧ ¬ Agrees w i j)

theorem finite_shape (hg : growthCheck (systemOf C) = false)
    (hw : Witness (summaryInstance C a b) w)
    (hmin : ∀ v, Witness (summaryInstance C a b) v → w.length ≤ v.length) :
    ShortDescription n w := by
  refine ⟨finite_length hg hw hmin, ?_⟩
  by_cases hl : w.length ≤ n
  · exact Or.inl hl
  right
  have hrepr : ∃ v x, w = v ++ [x] := by
    have h := List.take_succ_eq_append_getElem
      (l := w) (i := w.length - 1) (by omega)
    rw [show w.length - 1 + 1 = w.length by omega, List.take_length] at h
    exact ⟨_, _, h⟩
  obtain ⟨v, x, rfl⟩ := hrepr
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  rw [witness_iff_conditions] at hw
  have hconf : CutConflict C a b v := by
    apply Classical.byContradiction
    intro h
    have hv : Witness (summaryInstance C a b) v := by
      rw [witness_iff_conditions]
      refine ⟨hw.1, ?_, ?_, h⟩
      · rintro ⟨i, hi, m, hp, hd⟩
        exact hw.2.1 ⟨i, by simp; omega, m, by rwa [List.take_append_of_le_length hi], hd⟩
      · rintro ⟨_, _, hp⟩
        have := reverse_bound hg hp
        omega
    have := hmin v hv
    simp at this
    omega
  obtain ⟨i, j, hj, hi, hag, m, hp, hr⟩ := hconf
  have hjn := reverse_bound hg hr
  rw [List.length_take, Nat.min_eq_left hj] at hjn
  have hfail : ¬ Agrees (v ++ [x]) i j := by
    intro h
    exact hw.2.2.2 ⟨i, j, by simp; omega, hi, h, m,
      by rwa [List.take_append_of_le_length (Nat.le_trans hi hj)],
      by rwa [List.take_append_of_le_length hj]⟩
  have hne : i ≠ j := by
    rintro rfl
    exact hfail (List.prefix_refl _)
  exact ⟨v, x, i, j, rfl, by omega, hjn, hj, hag, hfail⟩

private theorem shortest {P : Word → Prop} (hw : P w) :
    ∃ v, P v ∧ ∀ u, P u → v.length ≤ u.length := by
  suffices h : ∀ m, ∀ v : Word, v.length = m → P v →
      ∃ z, P z ∧ ∀ u, P u → z.length ≤ u.length from h w.length w rfl hw
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro v hv h
    by_cases he : ∃ u, P u ∧ u.length < m
    · obtain ⟨u, hu, hlt⟩ := he
      exact ih _ hlt u rfl hu
    · exact ⟨v, h, fun u hu => Nat.le_of_not_gt (by
        intro hlt
        exact he ⟨u, hu, hv ▸ hlt⟩)⟩

/-- No satisfiability promise. The summary witness is the existing predicate,
and the left side quantifies over finite valuations of the original controls. -/
theorem finite_counterexample (C : List (Constraint n)) (a b : Fin n) :
    ¬ FiniteEntails C a b ↔ growthCheck (systemOf C) = false ∧
      ∃ w, Witness (summaryInstance C a b) w ∧ ShortDescription n w := by
  cases hg : growthCheck (systemOf C) with
  | true =>
    have h : FiniteEntails C a b := by
      intro rho hf hm
      exact (growthCheck_true_noFiniteModel C hg ⟨rho, hm, hf⟩).elim
    simp [h]
  | false =>
    rw [finiteEntails_iff_entails_of_uniform_reverse_pop C a b
          (growthCheck_false_bound _ hg), not_entails_iff_witness, and_iff_right rfl]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨v, hv, hmin⟩ := shortest hw
      exact ⟨v, hv, finite_shape hg hv hmin⟩
    · rintro ⟨w, hw, _⟩
      exact ⟨w, hw⟩

open ExpressionNormalization in
theorem finite_expr_counterexample (G : Input n) (s t : Expr n) :
    ¬ FiniteExprEntails G s t ↔
      growthCheck (systemOf (normalized G s t)) = false ∧
      ∃ w, Witness (summaryInstance (normalized G s t)
          ((naming G s t).ref s) ((naming G s t).ref t)) w ∧
        ShortDescription (naming G s t).total w := by
  rw [normalize_finite_entails_iff, finite_counterexample]

/-! ## From binary stopping tables to actual constraints

The interface specializes the stopping tables of Henglein et al. to Bool
letters and Boolean predicates. See the exact source mapping in the note. -/

structure StopTable (k : Nat) where
  start : Fin k
  sink : Fin k
  next : Fin k → Bool → Fin k
  target : Fin k → Bool
  admitted : Fin k → Fin k → Bool
  start_clear : target start = false
  sink_clear : target sink = false
  absorb : ∀ x, next sink x = sink
  stop : ∀ q, target q = true → ∀ x, next q x = sink
  irrefl : ∀ q, admitted q q = false

namespace StopTable

variable {k : Nat} (M : StopTable k)

def read (q : Fin k) (u : Word) : Fin k := u.foldl M.next q

/-- Strict comparisons in the stopping reader. Terminal cuts are included. -/
def Hole (u : Word) : Prop :=
  M.target (M.read M.start u) = true ∧
  ∀ i j : Nat, i < j → j ≤ u.length → u.drop j <+: u.drop i →
    M.admitted (M.read M.start (u.take i)) (M.read M.start (u.take j)) = false

def prune : Instance k where
  initial := M.start
  transitions := Vector.ofFn fun q =>
    if M.target q then (none, none) else (some (M.next q false), some (M.next q true))
  bad := Vector.ofFn fun _ => false
  final := Vector.ofFn M.target
  flags := Vector.ofFn fun q => Vector.ofFn (M.admitted q)

theorem step_prune (q : Fin k) (x : Bool) :
    step M.prune q x = if M.target q then none else some (M.next q x) := by
  cases x <;> cases h : M.target q <;>
    simp [step, prune, h]

theorem terminal : TerminalRealization.TerminalFinal M.prune := by
  intro q hq x
  have ht : M.target q = true := by
    simpa only [prune, AbsorbingTerminal.vector_get_ofFn] using hq
  rw [step_prune, if_pos ht]

private theorem read_sink (u : Word) : M.read M.sink u = M.sink := by
  unfold read
  induction u with
  | nil => rfl
  | cons x u ih => simpa only [List.foldl_cons, M.absorb] using ih

private theorem agrees_on_run (u : Word) (p q : Fin k)
    (h : runFrom M.prune p u = some q) : M.read p u = q := by
  unfold read
  induction u generalizing p with
  | nil => exact Option.some.inj h
  | cons x u ih =>
    rw [runFrom, step_prune] at h
    split at h
    · contradiction
    · exact ih _ h

private theorem target_run (u : Word) (p : Fin k) (h : M.target (M.read p u) = true)
    (i : Nat) : runFrom M.prune p (u.take i) = some (M.read p (u.take i)) := by
  induction u generalizing p i with
  | nil => simp [read, runFrom]
  | cons x u ih =>
    change M.target (M.read (M.next p x) u) = true at h
    have hp : M.target p = false := by
      cases hq : M.target p with
      | false => rfl
      | true =>
        rw [M.stop p hq, read_sink, M.sink_clear] at h
        contradiction
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.take_succ_cons, runFrom, step_prune, if_neg (by simp [hp])]
      exact ih _ h i

/-- Cutting off outgoing edges at targets preserves exactly the same words.
The strict condition gains harmless diagonals by irreflexivity. -/
theorem hole_iff_witness (u : Word) : M.Hole u ↔ Witness M.prune u := by
  have hs (ht : M.target (M.read M.start u) = true) (i : Nat) :
      stateAt M.prune u i = some (M.read M.start (u.take i)) :=
    M.target_run u M.start ht i
  constructor
  · rintro ⟨ht, ha⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i _
      rw [hs ht]
      simp only [Subtail.safeCheck, prune, AbsorbingTerminal.vector_get_ofFn, Bool.not_false]
    · rw [hs ht, List.take_length]
      simpa only [finalCheck, prune, AbsorbingTerminal.vector_get_ofFn] using ht
    · intro j hj i hi hag
      rw [hs ht, hs ht]
      have h : M.admitted (M.read M.start (u.take i)) (M.read M.start (u.take j)) = false := by
        by_cases he : i = j
        · rw [he, M.irrefl]
        · exact ha i j (by omega) hj hag
      simp [unflaggedCheck, prune, h]
  · intro hw
    have ht : M.target (M.read M.start u) = true := by
      have h := hw.2.1
      rw [stateAt, List.take_length] at h
      cases hr : runFrom M.prune M.prune.initial u with
      | none => simp [hr, finalCheck] at h
      | some q =>
        rw [hr] at h
        have he : M.read M.start u = q := M.agrees_on_run _ _ _ hr
        rw [he]
        simpa only [finalCheck, prune, AbsorbingTerminal.vector_get_ofFn] using h
    refine ⟨ht, ?_⟩
    intro i j hij hj hag
    have h := hw.2.2 j hj i (Nat.le_of_lt hij) hag
    rw [hs ht, hs ht] at h
    simpa [unflaggedCheck, prune, AbsorbingTerminal.vector_get_ofFn] using h

/-- A hole is exactly a failure of the bottom/product variable query on the
actual list of normalized clauses generated by the C030 constructor. -/
theorem reduction :
    ¬ Entails (TerminalRealization.constraints M.prune)
      (TerminalRealization.a M.start) (TerminalRealization.v M.start) ↔
      ∃ u, M.Hole u := by
  exact (TerminalRealization.not_entails_iff_witness M.prune M.terminal).trans
    (exists_congr fun u => (M.hole_iff_witness u).symm)

end StopTable
/-! ## Finite lower bound via unary automata -/

/-- An epsilon-free automaton over one letter. Natural numbers encode words. -/
structure Unary (k : Nat) where
  start : Fin k
  edge : Fin k → Fin k → Bool
  final : Fin k → Bool

namespace Unary

variable {k : Nat} (M : Unary k)

def accepts (q : Fin k) : Nat → Prop
  | 0 => M.final q = true
  | t+1 => ∃ r, M.edge q r = true ∧ accepts r t

def x (k : Nat) : Fin (k+4) := 0
def y (k : Nat) : Fin (k+4) := (0 : Fin (k+3)).succ
def z (k : Nat) : Fin (k+4) := (0 : Fin (k+2)).succ.succ
def bot (k : Nat) : Fin (k+4) := (0 : Fin (k+1)).succ.succ.succ
def state (q : Fin k) : Fin (k+4) := q.succ.succ.succ.succ

/-- The extra x must have no incoming automaton edges. This lets its value
contain just the prefixes of the selected address even for a recurrent start. -/
def constraints : List (Constraint (k+4)) :=
  [.denial (bot k)] ++ [.leq (x k) (state M.start)] ++ [.lower (x k) (bot k) (y k)] ++
    (List.finRange k).flatMap (fun q =>
      (if M.final q then [.upper (state q) (z k) (bot k)] else []) ++
      (List.finRange k).flatMap fun r =>
        if M.edge q r then [.upper (state q) (state r) (z k)] else [])

private theorem models (rho : Valuation (k+4)) :
    Models M.constraints rho ↔
      Below (rho (bot k)) bottom ∧ Below (rho (x k)) (rho (state M.start)) ∧
      Below (product (rho (x k)) (rho (bot k))) (rho (y k)) ∧
      ∀ q, (M.final q = true →
        Below (rho (state q)) (product (rho (z k)) (rho (bot k)))) ∧
        ∀ r, M.edge q r = true →
          Below (rho (state q)) (product (rho (state r)) (rho (z k))) := by
  simp only [constraints, TerminalRealization.models_append, TerminalRealization.models_singleton,
    TerminalRealization.models_fin_flat, TerminalRealization.models_if_true, Holds, and_assoc]

private abbrev zeros (t : Nat) : Word := List.replicate t false
private abbrev mark (t : Nat) : Word := zeros t ++ [true]

private theorem split_first (u : Word) :
    (∃ t, u = zeros t) ∨ ∃ t v, u = mark t ++ v := by
  induction u with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons c u ih =>
    cases c with
    | true => exact Or.inr ⟨0, u, rfl⟩
    | false =>
      rcases ih with ⟨t, rfl⟩ | ⟨t, v, rfl⟩
      · exact Or.inl ⟨t+1, by simp only [zeros, List.replicate_succ]⟩
      · exact Or.inr ⟨t+1, v, by simp only [mark, zeros, List.replicate_succ, List.cons_append]⟩

/-- The universal direction holds for arbitrary valuations. -/
theorem universal (hall : ∀ t, M.accepts M.start t) :
    Entails M.constraints (x k) (y k) := by
  intro rho hm u hu
  obtain ⟨hb, hx, hy, hq⟩ := (M.models rho).mp hm
  have reject (t : Nat) (q : Fin k) (ht : M.accepts q t) :
      ¬ (rho (state q)).nodes (mark t) := by
    induction t generalizing q with
    | zero =>
      intro h
      exact hb [] ((hq q).1 ht _ h)
    | succ t ih =>
      obtain ⟨r, he, htr⟩ := ht
      intro h
      have heq : mark (t+1) = false :: mark t := by
        simp only [mark, zeros, List.replicate_succ, List.cons_append]
      rw [heq] at h
      exact ih r htr ((hq q).2 r he _ h)
  rcases split_first u with ⟨t, rfl⟩ | ⟨t, v, rfl⟩
  · apply hy
    cases t with
    | zero => exact product_root _ _
    | succ t =>
      rw [show zeros (t+1) = false :: zeros t from List.replicate_succ]
      exact (rho (x k)).closed (zeros t) [false] (by
        simpa only [zeros, List.replicate_succ'] using hu)
  · exact (reject t M.start (hall t) (hx _ ((rho (x k)).closed _ v hu))).elim

/-- The value of state q contains the zero spine and a right marker at
exactly the missing lengths up to t. -/
private def value (t : Nat) (q : Fin k) : Tree where
  nodes u := (∃ i, i ≤ t ∧ u = zeros i) ∨ (∃ i, i ≤ t ∧ ¬ M.accepts q i ∧ u = mark i)
  closed := by
    intro u v h
    have hp := List.prefix_iff_eq_take.mp (List.prefix_append u v)
    rcases h with ⟨i, hi, he⟩ | ⟨i, hi, hn, he⟩
    · rw [he] at hp
      exact Or.inl ⟨min u.length i, by omega, by simpa only [zeros, List.take_replicate] using hp⟩
    · by_cases hv : v = []
      · subst v
        exact Or.inr ⟨i, hi, hn, by simpa only [List.append_nil] using he⟩
      · have hv' : 0 < v.length := List.length_pos_iff.mpr hv
        have hl := congrArg List.length he
        simp only [mark, zeros, List.length_append, List.length_replicate, List.length_singleton] at hl
        have hle : u.length ≤ (zeros i).length := by rw [List.length_replicate]; omega
        rw [he, mark, List.take_append_of_le_length hle] at hp
        exact Or.inl ⟨min u.length i, by omega, by simpa only [zeros, List.take_replicate] using hp⟩

private def path (t : Nat) : Tree where
  nodes u := u <+: mark t
  closed u v h := (List.prefix_append u v).trans h

private def full (t : Nat) : Tree where
  nodes u := u.length ≤ t+1
  closed u v h := by simp only [List.length_append] at h ⊢; omega

private theorem value_len {q : Fin k} {t : Nat} {u : Word}
    (h : (M.value t q).nodes u) : u.length ≤ t+1 := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, _, rfl⟩ <;>
    simp only [mark, zeros, List.length_replicate, List.length_append, List.length_singleton] <;> omega

private theorem value_final (t : Nat) (q : Fin k) (hq : M.final q = true) :
    Below (M.value t q) (product (full t) bottom) := by
  intro u hu
  have h := M.value_len hu
  cases u with
  | nil => exact product_root _ _
  | cons c u =>
    cases c with
    | false =>
      change u.length ≤ t+1
      rw [List.length_cons] at h
      omega
    | true =>
      rcases hu with ⟨i, _, he⟩ | ⟨i, _, hn, he⟩
      · cases i <;> simp [zeros, List.replicate_succ] at he
      · cases i with
        | zero => exact (hn hq).elim
        | succ i => simp [mark, zeros, List.replicate_succ] at he

private theorem value_edge (t : Nat) (q r : Fin k) (he : M.edge q r = true) :
    Below (M.value t q) (product (M.value t r) (full t)) := by
  intro u hu
  have h := M.value_len hu
  cases u with
  | nil => exact product_root _ _
  | cons c u =>
    cases c with
    | true =>
      change u.length ≤ t+1
      rw [List.length_cons] at h
      omega
    | false =>
      rw [product_left]
      rcases hu with ⟨i, hi, hu⟩ | ⟨i, hi, hn, hu⟩
      · cases i with
        | zero => contradiction
        | succ i =>
          exact Or.inl ⟨i, by omega, by simpa [zeros, List.replicate_succ] using hu⟩
      · cases i with
        | zero => simp [mark, zeros] at hu
        | succ i =>
          exact Or.inr ⟨i, by omega, fun h => hn ⟨r, he, h⟩,
            by simpa [mark, zeros, List.replicate_succ] using hu⟩

private def valuation (X Y Z B : Tree) (A : Fin k → Tree) : Valuation (k+4) :=
  Fin.cases (motive := fun _ => Tree) X
    (Fin.cases (motive := fun _ => Tree) Y
      (Fin.cases (motive := fun _ => Tree) Z (Fin.cases (motive := fun _ => Tree) B A)))

private theorem finite_valuation {X Y Z B : Tree} {A : Fin k → Tree}
    (hx : FiniteTree X) (hy : FiniteTree Y) (hz : FiniteTree Z) (hb : FiniteTree B)
    (ha : ∀ q, FiniteTree (A q)) : ∀ p, FiniteTree (valuation X Y Z B A p) := by
  intro p
  refine Fin.cases hx (fun p => ?_) p
  refine Fin.cases hy (fun p => ?_) p
  refine Fin.cases hz (fun p => ?_) p
  exact Fin.cases hb ha p

theorem satisfiable : FiniteSatisfiable M.constraints := by
  refine ⟨valuation bottom (product bottom bottom) bottom bottom (fun _ => bottom), ?_,
    finite_valuation finiteTree_bottom (finiteTree_product finiteTree_bottom finiteTree_bottom)
      finiteTree_bottom finiteTree_bottom (fun _ => finiteTree_bottom)⟩
  rw [M.models]
  exact ⟨fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ => ⟨fun _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩⟩

private theorem not_parent (t : Nat) :
    ¬ (product (path t) bottom).nodes (mark t) := by
  cases t with
  | zero => exact fun h => h
  | succ t =>
    have he : mark (t+1) = false :: mark t := by
      simp only [mark, zeros, List.replicate_succ, List.cons_append]
    rw [he, product_left]
    intro h
    have hp : mark t = (mark (t+1)).take (mark t).length := List.prefix_iff_eq_take.mp h
    have hl : (mark t).length = (zeros (t+1)).length := by simp [mark, zeros]
    rw [hl, show mark (t+1) = zeros (t+1) ++ [true] from rfl, List.take_left] at hp
    have hm : true ∈ mark t := by simp [mark]
    rw [hp] at hm
    simp [zeros] at hm

/-- For each missing unary word the particular address 0^t1 separates.
All state values in this same valuation are finite. -/
theorem missing (t : Nat) (ht : ¬ M.accepts M.start t) :
    ∃ rho : Valuation (k+4), (∀ p, FiniteTree (rho p)) ∧ Models M.constraints rho ∧
      (rho (x k)).nodes (List.replicate t false ++ [true]) ∧
      ¬ (rho (y k)).nodes (List.replicate t false ++ [true]) := by
  have hx : FiniteTree (path t) := by
    refine ⟨(mark t).length + 1, ?_⟩
    intro u hu
    exact Nat.lt_succ_of_le (List.IsPrefix.length_le hu)
  have hz : FiniteTree (full t) :=
    ⟨t+1+1, fun _ h => Nat.lt_succ_of_le h⟩
  have ha (q : Fin k) : FiniteTree (M.value t q) :=
    ⟨t+1+1, fun _ h => Nat.lt_succ_of_le (M.value_len h)⟩
  refine ⟨valuation (path t) (product (path t) bottom) (full t) bottom (M.value t),
    finite_valuation hx (finiteTree_product hx finiteTree_bottom) hz finiteTree_bottom ha,
    ?_, List.prefix_refl _, not_parent t⟩
  rw [M.models]
  refine ⟨fun _ h => h, ?_, fun _ h => h, fun q =>
    ⟨M.value_final t q, M.value_edge t q⟩⟩
  intro u hu
  obtain ⟨v, hv⟩ : u <+: mark t := hu
  apply (M.value t M.start).closed u v
  rw [hv]
  exact Or.inr ⟨t, Nat.le_refl t, ht, rfl⟩

/-- Unary NFA universality is equivalent to this finite-tree query. -/
theorem reduction : FiniteEntails M.constraints (x k) (y k) ↔ ∀ t, M.accepts M.start t := by
  constructor
  · intro h t
    apply Classical.byContradiction
    intro ht
    obtain ⟨rho, hf, hm, hx, hy⟩ := M.missing t ht
    exact hy (h rho hf hm _ hx)
  · intro hall rho _ hm
    exact M.universal hall rho hm

end Unary
end Subtail.Complexity70
