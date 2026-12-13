import Subtail.FPLiveGraph
import Subtail.FPOverlapSelect

/-! Apply the interval certificate before constructing any sampled graph.
The reverse walk and all subsequent refinements are unchanged. -/
namespace Subtail.FP.Overlap
open Live Recover Sparse Nest RankQuery RankQueryCoverage RankQueryFinishTrace RankQueryUnwind
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (plan : Plan D)

def chosen := select I T B a plan (stopsAt I B a)

theorem valid : chosen I T B a plan ⊆ stopsAt I B a :=
  select_sub I T B a plan _

/-- For a nonempty rest even the starting state is unchanged. For a stop
the replacement must support every transition used by the prefix. -/
theorem substitute {i : Pos B} {q : Fin k} {r : List (Bool × Fin k)}
    (ht : Tail I B i q r) (hf : (i,q) ∈ Trim.forward I B a) :
    ∃ p s, Tail I B i p s ∧ Live.terminal p s ∈ chosen I T B a plan ∧ Sim I q p ∧
      (r ≠ [] → p = q) ∧ pair I T B a i q r ⊑ pair I T B a i p s := by
  induction ht with
  | @last q hc =>
    have hq := (mem_stopsAt I B a q).mpr ⟨hc,hf⟩
    obtain ⟨p,hp,sim,le⟩ := select_cover I T B a plan _ hq
    have h := (mem_stopsAt I B a p).mp (valid I T B a plan hp)
    exact ⟨p,[],.last h.1,hp,sim,fun hn => (hn rfl).elim,le⟩
  | @more i q u b r hn hc st _ ih =>
    obtain ⟨p,s,ht,hp,sim,_,le⟩ := ih (Trim.descend I B a hf hn hc st)
    exact ⟨q,(b,p)::s,.more hn hc (sim b q st) ht,hp,fun _ _ h => h,fun _ => rfl,
      next_mono I T _ _ _ _ (fun _ => Dom.refl _) le⟩

variable (S : List D)

abbrev Cache := {g : Graph B S // g = model I T B a (chosen I T B a plan) S}

def initial : Cache I T B a plan [] :=
  let f := Trim.forward I B a
  let qs := select I T B a plan (candidates I B f)
  let rs := roots I T B a qs []
  let step := fun v => (arcs I T B a [] v).filter fun e => decide (e.2.1 ∈ f)
  ⟨(rs,Recover.walk step [] rs),rfl⟩

def add (x : D) (c : Cache I T B a plan S) : Cache I T B a plan (x::S) :=
  ⟨refineGraph I T B a S x c.val, by
    rw [c.property,refine_eq I T B a _ S (valid I T B a plan)]⟩

/-- Every retained entry is witnessed by one legal extension. -/
theorem actual_entry (hB : SafeReference I B) (c : Cache I T B a plan S)
    {t : Table S} (ht : t ∈ entries I B a S c.val) :
    ∃ X : Ext I B, X.a = a ∧ restrict S (response I T B X) = t := by
  apply (Trim.entries_iff I T B a S hB ⟨Trim.model I T B a S,rfl⟩ t).mp
  rw [c.property] at ht
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp ht
  exact List.mem_flatMap.mpr ⟨v,subset I T B a _ S (valid I T B a plan) hv,h⟩

/-- The replacement is outside the quantifier over future samples. -/
theorem uniform (hB : SafeReference I B) (X : Ext I B) (hx : X.a = a) :
    ∃ Y : Ext I B, Y.a = a ∧ Live.terminal Y.p Y.rest ∈ chosen I T B a plan ∧
      response I T B X ⊑ response I T B Y ∧
      ∀ (s : List D) (c : Cache I T B a plan s),
        restrict s (response I T B Y) ∈ entries I B a s c.val := by
  subst a
  obtain ⟨st,ht⟩ := (legal_and_result T X).1
  have hf := (Trim.forward_iff I B X.a _).mpr (.first st)
  obtain ⟨p,s,hs,hp,sim,_,le⟩ := substitute I T B X.a plan ht hf
  have step := sim _ _ st
  have safe := legal_safe_extension hB (show Legal I B X.a p s from ⟨step,hs⟩)
  refine ⟨⟨X.a,p,s,hB.nonempty,safe.firstReturn,safe.safe⟩,rfl,hp,le,?_⟩
  intro l c
  rw [c.property]
  have head := (Trim.forward_iff I B X.a _).mpr (.first step)
  exact List.mem_flatMap.mpr ⟨_,present I T B X.a _ l hs head hp,
    by rw [if_pos ⟨rfl,step⟩]; exact List.mem_cons_self⟩

def fetch (c : Cache I T B a plan S) := Max.thin true (entries I B a S c.val)

theorem fetch_spec (hB : SafeReference I B) (c : Cache I T B a plan S) :
    Sample (Across I T B 0 a) S (fetch I T B a plan S c) := by
  constructor
  · intro t ht
    obtain ⟨X,hx,he⟩ := actual_entry I T B a plan S hB c (Max.survivor true ht)
    exact ⟨_,⟨B,.refl B,X,hx,rfl⟩,he⟩
  · rintro r ⟨C,hc,h⟩
    have he := promotes_zero_eq hc
    subst C
    obtain ⟨X,hx,rfl⟩ := h
    obtain ⟨Y,_,_,le,hit⟩ := uniform I T B a plan hB X hx
    obtain ⟨t,ht,sub⟩ := Max.kept true (hit S c)
    exact ⟨t,ht,fun j => Dom.trans (a := restrict S (response I T B X) j)
      (b := restrict S (response I T B Y) j) ⟨le.1 _,le.2 _⟩ (sub j)⟩

def leaf := refineRows (fetch I T B a plan) (add I T B a plan) [] (initial I T B a plan)

theorem leaf_spec (hB : SafeReference I B) :
    Cover (Realizes (Across I T B 0 a)) (leaf I T B a plan).1 ∧
    ∀ x ∈ (leaf I T B a plan).2, Reaches (Across I T B 0 a) x :=
  refine_spec _ _ _ (regular I T B 0 a) (fun s => fetch_spec I T B a plan s hB) _ (by simp)

end Subtail.FP.Overlap
