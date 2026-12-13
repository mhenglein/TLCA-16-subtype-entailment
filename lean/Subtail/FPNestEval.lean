import Subtail.FPNestCache
import Subtail.FPNestSound

/-! An arbitrary number of sparse preimages. A solver at depth n returns
actual endpoint values covering all endpoints after n first returns. -/
namespace Subtail.FP.Nest
open RankQuery RankQueryCoverage RankQueryFinishTrace RankQueryUnwind
variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Code D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (n : Nat) (a : Bool)

def leaf := refineRows (fetchLeaf I T B a) (addLeaf I T B a) [] ⟨[],rfl⟩

omit [Code D] in
theorem leaf_spec (hB : SafeReference I B) :
    Cover (Realizes (Across I T B 0 a)) (leaf I T B a).1 ∧
    ∀ x ∈ (leaf I T B a).2, Reaches (Across I T B 0 a) x := by
  apply refine_spec _ _ _ (regular I T B 0 a) _ _ (by simp)
  intro s c
  rw [cached_eq]
  constructor
  · intro t ht
    obtain ⟨X,hx,he⟩ := Sparse.real_start I T B a s hB ht
    exact ⟨_,⟨B,.refl B,X,hx,rfl⟩,he⟩
  · rintro r ⟨C,hc,h⟩
    have he := promotes_zero_eq hc
    subst C
    obtain ⟨X,hx,rfl⟩ := h
    exact Sparse.covered_start I T B a s X hx

abbrev Solver (k : Nat) := ∀ {A : Type} [Dom A] [EnumF A] [Code A], Test k A → List A
def Solves (solve : Solver k) :=
  ∀ {A : Type} [Dom A] [EnumF A] [Code A] (U : Test k A),
    Cover (Values I U B n) (solve U)

variable (solve : Solver k)

def pool (s : List D) (_ : Unit) : List (Sparse.Table s) :=
  (solve (lift I T a s)).flatMap fun v => v.2.2.2.items

theorem pool_spec (hB : SafeReference I B) (hs : Solves I B n solve) (s : List D) (c : Unit) :
    Sample (Across I T B n a) s (pool I T a solve s c) := by
  have cover := hs (lift I T a s)
  constructor
  · intro t ht
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp ht
    obtain ⟨C,hc,rfl⟩ := cover.1 _ hv
    obtain ⟨r,hr,he⟩ := (local_sample I T C a s (promotes_safe hB hc)).1 _ hm
    exact ⟨r,⟨C,hc,hr⟩,he⟩
  · rintro r ⟨C,hc,hr⟩
    obtain ⟨v,hv,le⟩ := cover.2 _ ⟨C,hc,rfl⟩
    obtain ⟨u,hu,hru⟩ := (local_sample I T C a s (promotes_safe hB hc)).2 _ hr
    obtain ⟨t,ht,hut⟩ := box_le.mp le.2.2.2 u hu
    exact ⟨t,List.mem_flatMap.mpr ⟨v,hv,ht⟩,Dom.trans hru hut⟩

def outer := refineRows (pool I T a solve) (fun _ _ _ => ()) [] ()

theorem outer_spec (hB : SafeReference I B) (hs : Solves I B n solve) :
    Cover (Realizes (Across I T B n a)) (outer I T a solve).1 ∧
    ∀ x ∈ (outer I T a solve).2, Reaches (Across I T B n a) x :=
  refine_spec _ _ _ (regular I T B n a) (pool_spec I T B n a solve hB hs) () (by simp)

def levels : Nat → Solver k
  | 0 => fun U =>
    let G := prefixGraph I B
    [(settle (U.sys G) (U.sys_mono G) 0 (Nat.zero_le _)).val (endpoint B)]
  | 1 => fun U => EnumF.all.flatMap fun bit => (leaf I U B bit).1
  | m+2 => fun U => EnumF.all.flatMap fun bit => (outer I U bit (levels (m+1))).1

theorem levels_spec (hB : SafeReference I B) : Solves I B n (levels I B n) := by
  induction n with
  | zero =>
    intro A d e c U
    simp only [levels, (settle _ _ 0 _).property]
    constructor
    · intro y hy
      exact ⟨B,.refl B,(List.mem_singleton.mp hy).symm⟩
    · rintro _ ⟨C,hc,rfl⟩
      have eq := promotes_zero_eq hc
      subst C
      exact ⟨_,List.mem_singleton_self _,Dom.refl _⟩
  | succ n ih =>
    intro A d e c U
    cases n with
    | zero =>
      exact combine I U B 0 hB (fun bit => (leaf I U B bit).1)
        (fun bit => (leaf_spec I U B bit hB).1)
    | succ m =>
      exact combine I U B (m+1) hB (fun bit => (outer I U bit (levels I B (m+1))).1)
        (fun bit => (outer_spec I U B (m+1) bit (levels I B (m+1)) hB ih).1)

def check := (levels I B n T).any T.ok

theorem check_correct (hB : SafeReference I B) :
    check I T B n = true ↔ ∃ C, Promotes I n B C ∧ T.check (prefixGraph I C) = true := by
  have cover := levels_spec I B n hB T
  rw [check,List.any_eq_true]
  constructor
  · rintro ⟨y,hy,ok⟩
    obtain ⟨C,hc,rfl⟩ := cover.1 y hy
    exact ⟨C,hc,(T.check_prefix I C).mpr ok⟩
  · rintro ⟨C,hc,ok⟩
    obtain ⟨y,hy,le⟩ := cover.2 _ ⟨C,hc,rfl⟩
    exact ⟨y,hy,T.up le ((T.check_prefix I C).mp ok)⟩

theorem same_depth (hB : SafeReference I B) :
    check I (finish I) B n = (depth I n).check (prefixGraph I B) := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_correct _ _ _ _ hB,depth_correct _ _ _ hB,finish_iff]

end Subtail.FP.Nest
