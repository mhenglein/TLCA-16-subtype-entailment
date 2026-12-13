import Subtail.FPLiveLeaf

/-! Lift an optional greatest element through each nested test. The
certificate needs no enumeration of the lifted response domain. -/
namespace Subtail.FP.Live
open Sparse Nest RankQuery RankQueryCoverage RankQueryFinishTrace RankQueryUnwind
variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Code D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (n : Nat) (cap : Cap D)

def finishCap (k : Nat) : Cap (FinishD k) :=
  some ⟨(fun _ => true,fun _ => true,true),fun _ =>
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩⟩

def liftCap (s : List D) : Cap (LayerOn s k) :=
  cap.map fun h =>
    let top : Table s := fun _ => (h.val,h.val)
    let u := box [top]
    have high : ∀ v : Bag s, v ⊑ u := by
      intro v
      apply box_le.mpr
      intro t _
      obtain ⟨y,hy,le⟩ := box_cover (List.mem_singleton_self top)
      exact ⟨y,hy,Dom.trans (b := top) (fun _ => ⟨h.property _,h.property _⟩) le⟩
    ⟨(fun _ => h.val,fun _ => u,fun _ => u,u),fun _ =>
      ⟨fun _ => h.property _,fun _ => high _,fun _ => high _,high _⟩⟩

abbrev Solver (k : Nat) :=
  ∀ {A : Type} [Dom A] [EnumF A] [Code A], Test k A → Cap A → List A

def Solves (solve : Solver k) :=
  ∀ {A : Type} [Dom A] [EnumF A] [Code A] (U : Test k A) (h : Cap A),
    Cover (Values I U B n) (solve U h)

variable (a : Bool) (solve : Solver k)

def pool (s : List D) (_ : Unit) : List (Table s) :=
  (solve (lift I T a s) (liftCap cap s)).flatMap fun v => v.2.2.2.items

theorem pool_spec (hB : SafeReference I B) (hs : Solves I B n solve) (s : List D) (c : Unit) :
    Sample (Across I T B n a) s (pool I T cap a solve s c) := by
  have cover := hs (lift I T a s) (liftCap cap s)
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

def outer := refineRows (pool I T cap a solve) (fun _ _ _ => ()) [] ()

theorem outer_spec (hB : SafeReference I B) (hs : Solves I B n solve) :
    Cover (Realizes (Across I T B n a)) (outer I T cap a solve).1 ∧
    ∀ x ∈ (outer I T cap a solve).2, Reaches (Across I T B n a) x :=
  refine_spec _ _ _ (regular I T B n a) (pool_spec I T B n cap a solve hB hs) () (by simp)

def levels : Nat → Solver k
  | 0 => fun U _ =>
    let G := prefixGraph I B
    [(settle (U.sys G) (U.sys_mono G) 0 (Nat.zero_le _)).val (endpoint B)]
  | 1 => fun U h => EnumF.all.flatMap fun bit => (leaf I U B bit h).1
  | m+2 => fun U h => EnumF.all.flatMap fun bit => (outer I U h bit (levels (m+1))).1

theorem levels_spec (hB : SafeReference I B) : Solves I B n (levels I B n) := by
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
      exact combine I U B (m+1) hB (fun bit => (outer I U h bit (levels I B (m+1))).1)
        (fun bit => (outer_spec I U B (m+1) h bit (levels I B (m+1)) hB ih).1)

def check := (levels I B n T cap).any T.ok

theorem check_correct (hB : SafeReference I B) :
    check I T B n cap = true ↔ ∃ C, Promotes I n B C ∧ T.check (prefixGraph I C) = true := by
  have cover := levels_spec I B n hB T cap
  rw [check,List.any_eq_true]
  constructor
  · rintro ⟨y,hy,ok⟩
    obtain ⟨C,hc,rfl⟩ := cover.1 y hy
    exact ⟨C,hc,(T.check_prefix I C).mpr ok⟩
  · rintro ⟨C,hc,ok⟩
    obtain ⟨y,hy,le⟩ := cover.2 _ ⟨C,hc,rfl⟩
    exact ⟨y,hy,T.up le ((T.check_prefix I C).mp ok)⟩

theorem same_trim (hB : SafeReference I B) :
    check I T B n cap = Trim.check I T B n :=
  Bool.eq_iff_iff.mpr ((check_correct I T B n cap hB).trans (Trim.check_correct I T B n hB).symm)

end Subtail.FP.Live
