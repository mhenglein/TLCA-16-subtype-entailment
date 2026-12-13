import Subtail.FPPosetLeaf
import Subtail.FPOverlapEval

/-! Use the same outer iteration. The leaf is exact for every plan,
including lifted plans with only one projected coordinate. -/
namespace Subtail.FP.Poset
open Sparse Nest RankQuery RankQueryCoverage RankQueryFinishTrace RankQueryUnwind
open Overlap (Plan)
variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Code D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (n : Nat) (plan : Plan D)

def levels : Nat → Overlap.Solver k
  | 0 => fun U _ =>
    let G := prefixGraph I B
    [(settle (U.sys G) (U.sys_mono G) 0 (Nat.zero_le _)).val (endpoint B)]
  | 1 => fun U h => EnumF.all.flatMap fun bit => (leaf I U B bit h).1
  | m+2 => fun U h => EnumF.all.flatMap fun bit => (Overlap.outer I U h bit (levels (m+1))).1

theorem levels_spec (hB : SafeReference I B) : Overlap.Solves I B n (levels I B n) := by
  induction n with
  | zero =>
    intro A d e c U h
    simp only [levels, (settle _ _ 0 _).property]
    constructor
    · intro y hy
      exact ⟨B,.refl B,(List.mem_singleton.mp hy).symm⟩
    · rintro _ ⟨C,hc,rfl⟩
      have eq := promotes_zero_eq hc
      subst C
      exact ⟨_,List.mem_singleton_self _,Dom.refl _⟩
  | succ n ih =>
    intro A d e c U h
    cases n with
    | zero =>
      exact combine I U B 0 hB (fun bit => (leaf I U B bit h).1)
        (fun bit => (leaf_spec I U B bit h hB).1)
    | succ m =>
      exact combine I U B (m+1) hB (fun bit => (Overlap.outer I U h bit (levels I B (m+1))).1)
        (fun bit => (Overlap.outer_spec I U B (m+1) h bit (levels I B (m+1)) hB ih).1)

def check := (levels I B n T plan).any T.ok

theorem check_correct (hB : SafeReference I B) :
    check I T B n plan = true ↔ ∃ C, Promotes I n B C ∧ T.check (prefixGraph I C) = true := by
  have cover := levels_spec I B n hB T plan
  rw [check,List.any_eq_true]
  constructor
  · rintro ⟨y,hy,ok⟩
    obtain ⟨C,hc,rfl⟩ := cover.1 y hy
    exact ⟨C,hc,(T.check_prefix I C).mpr ok⟩
  · rintro ⟨C,hc,ok⟩
    obtain ⟨y,hy,le⟩ := cover.2 _ ⟨C,hc,rfl⟩
    exact ⟨y,hy,T.up le ((T.check_prefix I C).mp ok)⟩

theorem same_overlap (hB : SafeReference I B) :
    check I T B n plan = Overlap.check I T B n plan :=
  Bool.eq_iff_iff.mpr ((check_correct I T B n plan hB).trans
    (Overlap.check_correct I T B n plan hB).symm)

end Subtail.FP.Poset
