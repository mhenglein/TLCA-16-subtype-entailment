import Subtail.FPOverlapLeaf
import Subtail.FPLiveEval

/-! In a product we can refine a single coordinate. The remaining
coordinates use their full bounds. -/
namespace Subtail.FP.Overlap
open Sparse Nest RankQuery RankQueryCoverage RankQueryFinishTrace RankQueryUnwind
variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Code D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (n : Nat) (plan : Plan D)

/-- Split the final Boolean of the finish domain. -/
def finishPlan (k : Nat) : Plan (FinishD k) :=
  some ⟨(fun _ => true,fun _ => true,true),fun _ =>
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩,1,
    fun _ _ => some ((fun _ => true,fun _ => true,false),
      (fun _ => false,fun _ => false,true)),by
    intro l h m n e x _ _
    cases e
    cases hx : x.2.2 with
    | false => exact Or.inl ⟨fun _ _ => rfl,fun _ _ => rfl,fun ht => (by simp [hx] at ht)⟩
    | true => exact Or.inr ⟨Dom.low _,Dom.low _,fun _ => hx⟩⟩

/-- The sampled coordinate 0 is available as soon as the first cut has
been requested. A lifted split may widen the unexamined coordinates. -/
def liftPlan (s : List D) : Plan (LayerOn s k) :=
  plan.bind fun base =>
    let cap := Live.liftCap (k := k) (some ⟨base.top,base.greatest⟩) s
    if len : 0 < s.length then
      let j : Ix s := ⟨0,len⟩
      let top := cap.get (by rfl)
      let upper : D → LayerOn s k := fun m =>
        (fun i => if i = j then m else base.top,top.val.2)
      let lower : D → LayerOn s k := fun n =>
        (fun i => if i = j then n else Dom.bot,Dom.bot)
      some ⟨top.val,top.property,base.depth,
        fun l h => (base.split (l.1 j) (h.1 j)).map fun (m,n) => (upper m,lower n),by
          intro l h m n e x lo hi
          obtain ⟨⟨u,v⟩,eq,huv⟩ := Option.map_eq_some_iff.mp e
          cases huv
          rcases base.cover _ _ u v eq _ (lo.1 j) (hi.1 j) with left | right
          · refine Or.inl ⟨?_,(top.property x).2⟩
            intro i
            by_cases ij : i = j
            · subst i; simpa [upper] using left
            · simpa [upper,ij] using base.greatest (x.1 i)
          · refine Or.inr ⟨?_,Dom.low _⟩
            intro i
            by_cases ij : i = j
            · subst i; simpa [lower] using right
            · simpa [lower,ij] using Dom.low (x.1 i)⟩
    else fromCap cap

abbrev Solver (k : Nat) :=
  ∀ {A : Type} [Dom A] [EnumF A] [Code A], Test k A → Plan A → List A

def Solves (solve : Solver k) :=
  ∀ {A : Type} [Dom A] [EnumF A] [Code A] (U : Test k A) (h : Plan A),
    Cover (Values I U B n) (solve U h)

variable (a : Bool) (solve : Solver k)

def pool (s : List D) (_ : Unit) : List (Table s) :=
  (solve (lift I T a s) (liftPlan plan s)).flatMap fun v => v.2.2.2.items

theorem pool_spec (hB : SafeReference I B) (hs : Solves I B n solve) (s : List D) (c : Unit) :
    Sample (Across I T B n a) s (pool I T plan a solve s c) := by
  have cover := hs (lift I T a s) (liftPlan plan s)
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

def outer := refineRows (pool I T plan a solve) (fun _ _ _ => ()) [] ()

theorem outer_spec (hB : SafeReference I B) (hs : Solves I B n solve) :
    Cover (Realizes (Across I T B n a)) (outer I T plan a solve).1 ∧
    ∀ x ∈ (outer I T plan a solve).2, Reaches (Across I T B n a) x :=
  refine_spec _ _ _ (regular I T B n a) (pool_spec I T B n plan a solve hB hs) () (by simp)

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

theorem same_live (cap : Live.Cap D) (hB : SafeReference I B) :
    check I T B n plan = Live.check I T B n cap :=
  Bool.eq_iff_iff.mpr ((check_correct I T B n plan hB).trans (Live.check_correct I T B n cap hB).symm)

end Subtail.FP.Overlap
