import Subtail.FPEval
import Subtail.FPFinish
import Subtail.RankQueryDecision

/-!
Fixed-point terminal decision. The combinatorial rank argument is unchanged.
The last two proofs adapt the milestone and completeness arguments of
RankQueryDecision, feeding the safe chain directly to the new test.
-/
namespace Subtail.FP
open TerminalRank RankMilestones RankQuery RankQueryUnwind RankWitnessReference
open RankQueryDecision (safeReferenceCheck safeReferenceCheck_correct
  exists_maximal_milestone first_milestone_positive milestone_chain prefix_oneLetter)

variable {k : Nat}

/-- Each preimage has its own finite domain. -/
structure Packed (k : Nat) where
  D : Type
  dom : Dom D
  enum : EnumF D
  test : @Test k D dom

def pack {D : Type} [d : Dom D] [e : EnumF D] (T : Test k D) : Packed k :=
  ⟨D,d,e,T⟩

def Packed.check (P : Packed k) (G : Graph k) : Bool :=
  letI := P.dom
  letI := P.enum
  P.test.check G

def promoteOne (I : Instance k) (P : Packed k) : Packed k :=
  letI := P.dom
  letI := P.enum
  pack (pre I P.test)

theorem promoteOne_correct (I : Instance k) (P : Packed k) (B : Reference k)
    (hB : SafeReference I B) :
    (promoteOne I P).check (prefixGraph I B) = true ↔
      ∃ C, FirstReturnExt I B C ∧ P.check (prefixGraph I C) = true := by
  letI := P.dom
  letI := P.enum
  exact pre_correct I P.test B hB

def depth (I : Instance k) : Nat → Packed k
  | 0 => pack (finish I)
  | n+1 => promoteOne I (depth I n)

theorem depth_correct (I : Instance k) (n : Nat) (B : Reference k) (hB : SafeReference I B) :
    (depth I n).check (prefixGraph I B) = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  induction n generalizing B with
  | zero =>
    change (finish I).check _ = true ↔ _
    rw [finish_iff]
    exact ⟨fun h => ⟨B,.refl B,h⟩, fun ⟨_,hc,h⟩ => promotes_zero_eq hc ▸ h⟩
  | succ n ih =>
    rw [depth, promoteOne_correct _ _ _ hB]
    constructor
    · rintro ⟨C,he,hs⟩
      obtain ⟨D,hd,hf⟩ := (ih _ he.safe).mp hs
      exact ⟨D,.step he hd,hf⟩
    · rintro ⟨D,hd,hf⟩
      obtain ⟨C,he,hc⟩ := promotes_succ_iff.mp hd
      exact ⟨C,he,(ih _ he.safe).mpr ⟨D,hc,hf⟩⟩

def bounded (I : Instance k) (G : Graph k) : Bool :=
  (List.range (k - 2 + 1)).any fun n => (depth I n).check G

theorem bounded_spec (I : Instance k) (B : Reference k) (hB : SafeReference I B) :
    bounded I (prefixGraph I B) = true ↔
      ∃ n : Nat, n ≤ k - 2 ∧ ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [bounded, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, depth_correct I _ B hB]

def terminal (I : Instance k) : Bool :=
  witnessCheck I [] ||
  [false, true].any fun a =>
    (List.finRange k).any fun f => (List.finRange k).any fun p =>
      safeReferenceCheck I (oneLetter a f p) && bounded I (prefixGraph I (oneLetter a f p))

theorem terminal_spec (I : Instance k) :
    terminal I = true ↔
      Witness I [] ∨ ∃ (a : Bool) (f p : Fin k),
        SafeReference I (oneLetter a f p) ∧ bounded I (prefixGraph I (oneLetter a f p)) = true := by
  simp [terminal, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
    Bool.and_eq_true, witnessCheck_correct, safeReferenceCheck_correct]

theorem terminal_sound (I : Instance k) (h : terminal I = true) : ∃ w, Witness I w := by
  rcases (terminal_spec I).mp h with hw | ⟨a,f,p,hB,hc⟩
  · exact ⟨[],hw⟩
  obtain ⟨_,_,C,hchain,hf⟩ := (bounded_spec I _ hB).mp hc
  obtain ⟨_,hw⟩ := RankQueryFinishTrace.finish_implies_witness I C (promotes_safe hB hchain) hf
  exact ⟨_,hw⟩

theorem reference_bounded (I : Instance k) (C : Reference k)
    (hC : SafeReference I C)
    (hend : C.label C.word.length = I.initial)
    (hbound : ∀ j, j ≤ C.word.length → rank (C.word.take j) ≤ k - 1) :
    bounded I (prefixGraph I (prefixRef C 1)) = true := by
  obtain ⟨H, m, hH, hm, hmax⟩ := exists_maximal_milestone C.word hC.nonempty
  have he := first_milestone_exact hH hm
  have hHbound : H ≤ k - 1 := by have := hbound m hm.1; omega
  have hmpos := first_milestone_positive hH hm
  have hB := prefixRef_safe I hC hmpos hm.1
  have hbase := prefixRef_safe I hC (by omega : 0 < 1) (by have := hC.nonempty; omega)
  have hfinish := RankQueryFinishTrace.maximal_rank_completion_finishes I
    (prefixRef C m) C hB hC
    ⟨List.take_prefix m C.word, fun _ _ => rfl⟩ hend
    (by intro j hj; change rank (C.word.take j) ≤ rank (C.word.take m); rw [he]; exact hmax j hj)
  have hmilestone : FirstMilestone C.word ((H - 1) + 1) m := by
    simpa [Nat.sub_add_cancel hH] using hm
  have hchain := milestone_chain I C hC hmilestone
  exact (bounded_spec I _ hbase).mpr ⟨H - 1, by omega, prefixRef C m, hchain, hfinish⟩

theorem terminal_complete (I : Instance k) (ht : TerminalFinals I)
    {w : Word} (hw : Witness I w) : terminal I = true := by
  apply (terminal_spec I).mpr
  by_cases hne : w = []
  · exact Or.inl (hne ▸ hw)
  · right
    have hC := witnessRef_safe I hw hne
    have hf := hw.2.1
    simp only [stateAt, List.take_length] at hf
    cases hr : runFrom I I.initial w with
    | none => simp [hr, finalCheck] at hf
    | some f =>
      have hfinal : I.final.get f = true := by simpa [hr, finalCheck] using hf
      have hbound : ∀ j, j ≤ (witnessRef I w).word.length →
          rank ((witnessRef I w).word.take j) ≤ k - 1 := by
        intro j _
        exact reversed_prefix_rank_le I ht hr hfinal j
      have hs := reference_bounded I (witnessRef I w)
        hC (witnessRef_end I w) hbound
      obtain ⟨a, f', p, hB, he⟩ := prefix_oneLetter I (witnessRef I w) hC
      exact ⟨a, f', p, hB, he ▸ hs⟩

theorem terminal_correct (I : Instance k) (ht : TerminalFinals I) :
    terminal I = true ↔ ∃ w : Word, Witness I w :=
  ⟨terminal_sound I, fun ⟨_,h⟩ => terminal_complete I ht h⟩

end Subtail.FP
