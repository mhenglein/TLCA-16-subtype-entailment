import Subtail.RankQueryFinishTrace
import Subtail.RankQuerySound

/-!
# Fixed-point endpoint traces

This module records the literal first-return generator used by the fixed-point
experiment. It reuses the labelled word and walk definitions in RankQuerySound.
`Tail` witnesses a single finite suffix for all table entries.
-/
namespace Subtail
namespace FP

open TerminalRank RankMilestones RankQuery RankQuerySound RankQueryFinishTrace

variable {k : Nat}

abbrev Pos (B : Reference k) := Fin (B.word.length + 1)

def adv (B : Reference k) (v : Pos B) (b : Bool) : Pos B :=
  ⟨RankQuery.advance B.word v.val b, Nat.lt_succ_of_le (RankQuery.advance_le _ _ _)⟩

def clear (I : Instance k) (c : Colour k) (q : Fin k) : Bool :=
  !I.bad.get q && !((I.flags.get q).get q) && !(c.mask.get q)

def oldColour (I : Instance k) (B : Reference k) (v : Pos B) : Colour k :=
  (prefixGraph I B).colour v

inductive Tail (I : Instance k) (B : Reference k) :
    Pos B → Fin k → List (Bool × Fin k) → Prop
  | last {q : Fin k}
      (hc : clear I (oldColour I B (endpoint B)) q = true) :
      Tail I B (endpoint B) q []
  | more {h : Pos B} {q p : Fin k} {b : Bool} {rest : List (Bool × Fin k)}
      (hne : h.val ≠ B.word.length)
      (hc : clear I (oldColour I B h) q = true)
      (hs : step I p b = some q)
      (ht : Tail I B (adv B h b) p rest) :
      Tail I B h q ((b, p) :: rest)

def Legal (I : Instance k) (B : Reference k) (a : Bool) (p : Fin k)
    (rest : List (Bool × Fin k)) : Prop :=
  step I p a = some (B.label B.word.length) ∧
    Tail I B (adv B (parent B) a) p rest

theorem Tail.head_clear {I : Instance k} {B : Reference k} {h : Pos B}
    {q : Fin k} {ext : List (Bool × Fin k)}
    (ht : Tail I B h q ext) : clear I (oldColour I B h) q = true := by
  cases ht with
  | last hc => exact hc
  | more _ hc _ _ => exact hc

theorem Tail.end_walk {I : Instance k} {B : Reference k} {h : Pos B}
    {q : Fin k} {ext : List (Bool × Fin k)}
    (ht : Tail I B h q ext) :
    RankQuerySound.walkTo B h.val (ext.map Prod.fst) = B.word.length := by
  cases ht with
  | last _ => rfl
  | more hne hc hs ht =>
    simpa [RankQuerySound.walkTo, adv] using (Tail.end_walk ht)

theorem Tail.revRun {I : Instance k} {B : Reference k} {h : Pos B}
    {q : Fin k} {ext : List (Bool × Fin k)}
    (ht : Tail I B h q ext) : RevRun I q ext := by
  induction ht with
  | last _ => trivial
  | more hne hc hs ht ih => exact ⟨hs, ih⟩

theorem Tail.safeWalk {I : Instance k} {B : Reference k} {h : Pos B}
    {q : Fin k} {ext : List (Bool × Fin k)}
    (ht : Tail I B h q ext) : SafeWalk I B h.val ext := by
  cases ht with
  | last _ => trivial
  | @more h q p b rest hne hc hs ht =>
    have hh := ht.head_clear
    have hh' : (I.bad.get p = false ∧
        (I.flags.get p).get p = false) ∧
        (mask I B (adv B h b).val).get p = false := by
      simpa [clear, oldColour, prefixGraph, adv] using hh
    simp only [SafeWalk]
    refine ⟨hh'.1.1, hh'.1.2, hh'.2, Tail.safeWalk ht⟩

theorem Tail.noHit {I : Instance k} {B : Reference k} {h : Pos B}
    {q : Fin k} {ext : List (Bool × Fin k)}
    (ht : Tail I B h q ext) : NoHit B h.val ext := by
  cases ht with
  | last _ =>
    intro i hi
    simp at hi
  | @more h q p b rest hne hc hs ht =>
    intro i hi
    cases i with
    | zero => simpa [RankQuerySound.walkTo] using hne
    | succ i =>
      have hi' : i < rest.length := by simpa using hi
      have htail := Tail.noHit ht i hi'
      simpa [RankQuerySound.walkTo, adv, List.take_succ_eq_append_getElem,
        List.map_cons] using htail

theorem legal_to_revRun {I : Instance k} {B : Reference k} {a : Bool}
    {p : Fin k} {rest : List (Bool × Fin k)}
    (h : Legal I B a p rest) :
    RevRun I (B.label B.word.length) ((a, p) :: rest) := by
  exact ⟨h.1, h.2.revRun⟩

theorem legal_to_safeWalk {I : Instance k} {B : Reference k} {a : Bool}
    {p : Fin k} {rest : List (Bool × Fin k)}
    (h : Legal I B a p rest) :
    SafeWalk I B (failureParent B.word) ((a, p) :: rest) := by
  have hhead := h.2.head_clear
  have hhead' : (I.bad.get p = false ∧
      (I.flags.get p).get p = false) ∧
      (mask I B (adv B (parent B) a).val).get p = false := by
    simpa [clear, oldColour, prefixGraph, adv] using hhead
  have htail := h.2.safeWalk
  have hs : SafeWalk I B (adv B (parent B) a).val rest := htail
  change SafeWalk I B (failureParent B.word) ((a, p) :: rest)
  simp only [SafeWalk]
  refine ⟨?_, ?_, ?_, hs⟩
  · exact hhead'.1.1
  · exact hhead'.1.2
  · exact hhead'.2

theorem legal_to_end {I : Instance k} {B : Reference k} {a : Bool}
    {p : Fin k} {rest : List (Bool × Fin k)}
    (h : Legal I B a p rest) :
    RankQuerySound.walkTo B (failureParent B.word) (((a, p) :: rest).map Prod.fst) = B.word.length := by
  simpa [RankQuerySound.walkTo, adv, parent] using h.2.end_walk

theorem legal_to_noHit {I : Instance k} {B : Reference k} {a : Bool}
    {p : Fin k} {rest : List (Bool × Fin k)}
    (hm : 0 < B.word.length) (h : Legal I B a p rest) :
    NoHit B (failureParent B.word) ((a, p) :: rest) := by
  have hparent : failureParent B.word < B.word.length := by
    exact (failureParent_spec B.word hm).2.1
  have h₁ : NoHit B (failureParent B.word) [(a, p)] := by
    intro i hi
    cases i with
    | zero => simpa [RankQuerySound.walkTo] using (Nat.ne_of_lt hparent)
    | succ i => simp at hi
  have h₂ : NoHit B (adv B (parent B) a).val rest := h.2.noHit
  have h' := noHit_append h₁ h₂
  simpa [adv, parent, List.map_cons, RankQuerySound.walkTo] using h'

theorem legal_safe_extension {I : Instance k} {B : Reference k} {a : Bool}
    {p : Fin k} {rest : List (Bool × Fin k)} (hB : SafeReference I B)
    (h : Legal I B a p rest) :
    FirstReturnExt I B (extRef B ((a, p) :: rest)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hn := legal_to_noHit hB.nonempty h
    exact extRef_safe I B hB _ (by simp) (legal_to_revRun h)
      (legal_to_safeWalk h) (legal_to_end h) (by
        intro i hi hli
        exact hn i (by simpa using hli))
  · rw [extRef_word]
    exact List.prefix_append _ _
  · intro j hj
    exact extRef_label_le B _ hj
  · exact extRef_firstReturn B hB.nonempty _ (by simp)
      (legal_to_end h) (by
        intro i hi hli
        have hn := legal_to_noHit hB.nonempty h
        exact hn i (by simpa using hli))

end FP
end Subtail
