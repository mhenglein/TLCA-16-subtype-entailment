import Subtail.FPTrimGraph
import Subtail.FPRecoverEval

/-! The forward search runs once, before the first row request. Subsequent
updates use only the trimmed seeds and labelled edges. -/
namespace Subtail.FP.Trim
open Recover Sparse Nest RankQuery RankQueryCoverage RankQueryFinishTrace RankQueryUnwind
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D)

abbrev Cache := {g : Graph B S // g = model I T B a S}

def add (x : D) (c : Cache I T B a S) : Cache I T B a (x::S) :=
  ⟨refineGraph I T B a S x c.val,by rw [c.property,refine_eq]⟩

def initial : Cache I T B a [] :=
  let f := forward I B a
  let rs := (stops I T B a ([] : List D)).filter fun v => decide (v.1 ∈ f)
  let step := fun v => (arcs I T B a [] v).filter fun e => decide (e.2.1 ∈ f)
  ⟨(rs,Recover.walk step [] rs),rfl⟩

def fetch (c : Cache I T B a S) := Max.thin true (entries I B a S c.val)

/-- Before thinning we have every response exactly, including those that
were hidden at earlier samples. Each table uses just one extension. -/
theorem entries_iff (hB : SafeReference I B) (c : Cache I T B a S) (t : Table S) :
    t ∈ entries I B a S c.val ↔
      ∃ X : Ext I B, X.a = a ∧ restrict S (response I T B X) = t := by
  rw [c.property]
  constructor
  · intro h
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,q,r,ht,rfl⟩ := ((exact_nodes I T B a S v).mp hv).1
    unfold vertex at h
    by_cases ok : i = adv B (parent B) a ∧ step I q a = some (B.label B.word.length)
    · erw [if_pos ok] at h
      obtain ⟨rfl,hs⟩ := ok
      have safe := legal_safe_extension hB (show Legal I B a q r from ⟨hs,ht⟩)
      exact ⟨⟨a,q,r,hB.nonempty,safe.firstReturn,safe.safe⟩,rfl,(List.mem_singleton.mp h).symm⟩
    · erw [if_neg ok] at h
      cases h
  · rintro ⟨X,hx,rfl⟩
    subst a
    have leg := (legal_and_result T X).1
    exact List.mem_flatMap.mpr ⟨_,present I T B X.a S leg.2 ((forward_iff _ _ _ _).mpr (.first leg.1)),
      by rw [if_pos ⟨rfl,leg.1⟩]; exact List.mem_cons_self⟩

theorem fetch_spec (hB : SafeReference I B) (c : Cache I T B a S) :
    Sample (Across I T B 0 a) S (fetch I T B a S c) := by
  constructor
  · intro t ht
    obtain ⟨X,hx,he⟩ := (entries_iff I T B a S hB c t).mp (Max.survivor true ht)
    exact ⟨_,⟨B,.refl B,X,hx,rfl⟩,he⟩
  · rintro r ⟨C,hc,h⟩
    have he := promotes_zero_eq hc
    subst C
    obtain ⟨X,hx,rfl⟩ := h
    exact Max.kept true ((entries_iff I T B a S hB c _).mpr ⟨X,hx,rfl⟩)

def leaf := refineRows (fetch I T B a) (add I T B a) [] (initial I T B a)

theorem leaf_spec (hB : SafeReference I B) :
    Cover (Realizes (Across I T B 0 a)) (leaf I T B a).1 ∧
    ∀ x ∈ (leaf I T B a).2, Reaches (Across I T B 0 a) x :=
  refine_spec _ _ _ (regular I T B 0 a) (fun s => fetch_spec I T B a s hB) _ (by simp)

def levels : Nat → Solver k
  | 0 => fun U =>
    let G := prefixGraph I B
    [(settle (U.sys G) (U.sys_mono G) 0 (Nat.zero_le _)).val (endpoint B)]
  | 1 => fun U => EnumF.all.flatMap fun bit => (leaf I U B bit).1
  | m+2 => fun U => EnumF.all.flatMap fun bit => (outer I U bit (levels (m+1))).1

variable (n : Nat)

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

variable [Code D]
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

theorem same_recovery (hB : SafeReference I B) :
    check I T B n = Recover.check I T B n :=
  Bool.eq_iff_iff.mpr ((check_correct I T B n hB).trans (Recover.check_correct I T B n hB).symm)

end Subtail.FP.Trim
