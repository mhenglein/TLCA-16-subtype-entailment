import Subtail.FPNestOrbit
import Subtail.FPTerminal

/-! Combine actual response values across the last step of a chain. -/
namespace Subtail.FP.Nest
open Sparse RankQuery RankQueryCoverage RankQueryFinishTrace RankQueryUnwind
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (n : Nat) (a : Bool)

def Responses (r : PairT D) := ∃ X : Ext I B, X.a = a ∧ response I T B X = r

def Across (r : PairT D) := ∃ C, Promotes I n B C ∧ Responses I T C a r

theorem regular : Regular (Across I T B n a) := by
  rintro r ⟨C,_,X,_,rfl⟩
  exact response_mono I T C X

def endValue := T.value (prefixGraph I B) (endpoint B)

def Values (x : D) := ∃ C, Promotes I n B C ∧ endValue I T C = x

theorem actual (X : Ext I B) :
    finalValue (response I T B X) = endValue I T X.C := by
  rw [endValue,feedback_eq T X,response,result_eq]
  rfl

theorem unsnoc {C : Reference k} (h : Promotes I (n+1) B C) :
    ∃ A, Promotes I n B A ∧ FirstReturnExt I A C := by
  induction n generalizing B with
  | zero =>
    obtain ⟨A,ha,hz⟩ := promotes_succ_iff.mp h
    exact ⟨B,.refl B,promotes_zero_eq hz ▸ ha⟩
  | succ n ih =>
    obtain ⟨A,ha,hc⟩ := promotes_succ_iff.mp h
    obtain ⟨E,he,hl⟩ := ih A hc
    exact ⟨E,.step ha he,hl⟩

theorem last_step (hB : SafeReference I B) (y : D) :
    Values I T B (n+1) y ↔ ∃ b, Realizes (Across I T B n b) y := by
  constructor
  · rintro ⟨C,h,rfl⟩
    obtain ⟨A,ha,hc⟩ := unsnoc I B n h
    obtain ⟨X,e⟩ := exists_ext I A C (promotes_safe hB ha) hc
    have eq : endValue I T C = endValue I T X.C := by
      let readEnd := fun G : Graph k => (List.finRange G.size).reverse.head?.map (T.value G)
      have read (L : Reference k) : readEnd (prefixGraph I L) = some (endValue I T L) := by
        change (List.finRange (L.word.length+1)).reverse.head?.map (T.value (prefixGraph I L)) = _
        rw [List.finRange_succ_last,List.reverse_append]
        rfl
      exact Option.some.inj ((read C).symm.trans ((congrArg readEnd e).trans (read X.C)))
    exact ⟨X.a,_,⟨A,ha,X,rfl,rfl⟩,(actual I T A X).trans eq.symm⟩
  · rintro ⟨b,r,⟨A,ha,X,_,rfl⟩,rfl⟩
    have he := legal_safe_extension (promotes_safe hB ha) (legal_and_result T X).1
    exact ⟨X.C,RankQueryDecision.promotes_snoc I ha he,(actual I T A X).symm⟩

theorem combine (hB : SafeReference I B) (f : Bool → List D)
    (hf : ∀ b, Cover (Realizes (Across I T B n b)) (f b)) :
    Cover (Values I T B (n+1)) (EnumF.all.flatMap f) := by
  constructor
  · intro y hy
    obtain ⟨b,_,hm⟩ := List.mem_flatMap.mp hy
    exact (last_step I T B n hB y).mpr ⟨b,(hf b).1 y hm⟩
  · intro y hy
    obtain ⟨b,hr⟩ := (last_step I T B n hB y).mp hy
    obtain ⟨z,hz,le⟩ := (hf b).2 y hr
    exact ⟨z,List.mem_flatMap.mpr ⟨b,EnumF.mem _,hz⟩,le⟩

end Subtail.FP.Nest
