import Subtail.RankQueryCoverage
import Subtail.PeriodicMonitorComplete

/-! The labelled generator in §6 and the safe prefix in §10. -/
namespace Subtail.PaperPaths
open RankQuery RankQuerySound RankMilestones FirstReturnGraph
open AbsorbingTerminal PeriodicRun PeriodicMonitor

variable {k : Nat}

/-- The cursor tests use only the old graph and the labels on the trace. -/
def Generated (I : Instance k) (B : Reference k) (xs : List (Bool × Fin k)) : Prop :=
  GeneratorFirstHit (extRef B xs).word B.word.length ∧
  RevRun I (B.label B.word.length) xs ∧ SafeWalk I B (failureParent B.word) xs

/-- Read the four facts at successive fresh positions as a labelled walk. -/
private theorem trace_checks (I : Instance k) (B : Reference k) (q : Fin k)
    (v : Nat) (xs : List (Bool × Fin k))
    (h : ∀ i, (hi : i < xs.length) →
      step I xs[i].2 xs[i].1 = some (RankQuerySound.stateAt q xs i) ∧
      I.bad.get xs[i].2 = false ∧ (I.flags.get xs[i].2).get xs[i].2 = false ∧
      (RankQuery.mask I B (walkTo B v ((xs.map Prod.fst).take (i+1)))).get xs[i].2 = false) :
    RevRun I q xs ∧ SafeWalk I B v xs := by
  induction xs generalizing q v with
  | nil => exact ⟨trivial,trivial⟩
  | cons e xs ih =>
    obtain ⟨a,p⟩ := e
    obtain ⟨hs,hb,hf,hm⟩ := h 0 (by simp)
    have rest : RevRun I p xs ∧ SafeWalk I B (RankQuery.advance B.word v a) xs := by
      apply ih
      intro i hi
      have t := h (i+1) (by simpa using hi)
      rw [RankQuerySound.stateAt_cons _ _ _ _ (by omega)] at t
      simpa [walkTo] using t
    exact ⟨⟨hs,rest.1⟩, hb,hf,hm,rest.2⟩

/-- Lemma 6.1, including old-label agreement, the diagonal flag and the
old mask at the literal failure-parent cursor. -/
theorem generator_iff (I : Instance k) (B : Reference k) (hB : SafeReference I B)
    (xs : List (Bool × Fin k)) :
    Generated I B xs ↔ FirstReturnExt I B (extRef B xs) := by
  have hm := hB.nonempty
  have len := extRef_length B xs
  have diff : (extRef B xs).word.length - B.word.length = xs.length := by omega
  constructor
  · rintro ⟨hg,rev,safe⟩
    have hr := (generator_first_hit_iff hm).mp hg
    obtain ⟨hlt,hend,hbefore⟩ := hg
    rw [diff,extRef_word,cursor_eq_walk B _ (by simp),
      List.take_of_length_le (by simp)] at hend
    rw [diff,extRef_word] at hbefore
    have early (i) (_ : 0 < i) (hi : i < xs.length) :
        walkTo B (failureParent B.word) ((xs.map Prod.fst).take i) ≠ B.word.length := by
      have hh := hbefore i hi
      rw [cursor_eq_walk B _ (by simpa using Nat.le_of_lt hi)] at hh
      exact Nat.ne_of_lt hh
    exact ⟨extRef_safe I B hB xs (by omega) rev safe hend early,
      List.prefix_append _ _, fun _ hj => extRef_label_le B xs hj, hr⟩
  · intro h
    have hr := h.firstReturn
    refine ⟨(generator_first_hit_iff hm).mpr hr, ?_⟩
    apply trace_checks
    intro i hi
    have hj : B.word.length + i < (extRef B xs).word.length := by omega
    have hn : B.word.length + (i+1) ≤ (extRef B xs).word.length := by omega
    have stepAt := h.safe.run _ hj
    have letter := extRef_getElem? B xs i
    rw [List.getElem?_eq_getElem hj, List.getElem?_map, List.getElem?_eq_getElem hi] at letter
    rw [Nat.add_assoc, extRef_label_add, extRef_label_add,
      RankQuerySound.stateAt_succ _ _ hi, Option.some.inj letter] at stepAt
    have bad := h.safe.safe _ hn
    rw [extRef_label_add, RankQuerySound.stateAt_succ _ _ hi] at bad
    refine ⟨stepAt,bad,?_⟩
    have clear := h.safe.border _ hn
    rw [RankQueryFirstReturn.mask_get_eq] at clear
    have pair := (fresh_clear_iff hm hr (by omega) hn
      (fun p t => (I.flags.get p).get t) (extRef B xs).label).mp clear
    rw [Nat.add_sub_cancel_left,extRef_label_add,RankQuerySound.stateAt_succ _ _ hi] at pair
    have hc := RankQuerySound.cursor_le B xs hm (d := i+1) hi
    rw [frMask_ext I B xs hm hc, extRef_word,
      cursor_eq_walk B _ (by rw [List.length_map]; omega)] at pair
    exact pair

/-- The paper's good prefix requires both the run and the suffix test. -/
def GoodPrefix (I : Instance k) (w c : Word) (q : Fin k) : Prop :=
  SafeRun I I.initial w q ∧ PrefixGood I w c

theorem goodPrefix_of_witness (I : Instance k) {w : Word} {q : Fin k}
    (hw : Witness I w) (hq : Subtail.stateAt I w w.length = some q) (c : Word) :
    GoodPrefix I w c q :=
  ⟨witness_safeRun I hw hq, prefixGood_of_witness I hw c⟩

theorem accepted_path_iff_goodPrefix (I : Instance k) (c : Word)
    (hc : 0 < c.length) (q : Fin k) (start : State k c)
    (hseed : seed q c = some start) (hq : safeState I q = true) :
    (∃ finish, Path I c start finish ∧ accepts I finish = true) ↔
      ∃ w, GoodPrefix I w c q :=
  PeriodicMonitorComplete.accepted_path_iff I c hc q start hseed hq

end Subtail.PaperPaths
