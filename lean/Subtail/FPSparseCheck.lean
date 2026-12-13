import Subtail.FPSparseOrbit

/-! Rebuild on a missing input. Each inserted row comes from the bottom
iteration of a single legal first return with the specified first bit. -/
namespace Subtail.FP.Sparse
open RankQuery RankQueryCoverage RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D)

abbrev response (X : Ext I B) := result I T B X.a X.p X.rest

def Reachable (x : D) :=
  ∃ X : Ext I B, X.a = a ∧ ∃ n, x = seq (response I T B X).1 n

def Accept := ∃ X : Ext I B, X.a = a ∧ wins T (response I T B X) = true

theorem response_mono (X : Ext I B) :
    Mono (response I T B X).1 ∧ Mono (response I T B X).2 := by
  have hm : Mono (vals T X) := fun {_ _} hx =>
    mu_mono (fun {_ _} hv => cut_mono T X (Dom.refl _) hv)
      (fun {_ _} hv => cut_mono T X (Dom.refl _) hv)
      (fun _ => cut_mono T X hx (Dom.refl _))
  rw [response, result_eq]
  exact ⟨fun {_ _} h => hm h _, fun {_ _} h => hm h _⟩

theorem real_start (hB : SafeReference I B) {t : Table S}
    (ht : t ∈ starts I T B a S) :
    ∃ X : Ext I B, X.a = a ∧ restrict S (response I T B X) = t := by
  obtain ⟨p,st,hit⟩ := (starts_iff I T B a S t).mp ht
  obtain ⟨rest,hr,he⟩ := (output I T B a S).property.1 _ _ _ hit
  have safe := legal_safe_extension hB (show Legal I B a p rest from ⟨st,hr⟩)
  exact ⟨⟨a,p,rest,hB.nonempty,safe.firstReturn,safe.safe⟩,rfl,he⟩

theorem covered_start (X : Ext I B) (ha : X.a = a) :
    ∃ t ∈ starts I T B a S, restrict S (response I T B X) ⊑ t := by
  subst a
  have leg := (legal_and_result T X).1
  obtain ⟨t,ht,le⟩ := complete I T B X.a S leg.2
  exact ⟨t,(starts_iff _ _ _ _ _ _).mpr ⟨X.p,leg.1,ht⟩,le⟩

/-- Only the retained fixed point y is needed. The losing representative
supplies an upper bound at y even when the smaller orbit leaves S. -/
theorem transfer {r w : PairT D} (hr : Mono r.1 ∧ Mono r.2) (hw : Mono w.1)
    (hy : mu w.1 ∈ S) (le : restrict S r ⊑ restrict S w)
    (win : wins T r = true) : wins T w = true := by
  obtain ⟨j,hj⟩ := List.get_of_mem hy
  have point := le j
  simp only [restrict,hj] at point
  have bound := mu_le hr.1 (Dom.trans point.1 (sub_of_eq (mu_eq hw).symm))
  exact T.up (Dom.trans (hr.2 bound) point.2) win

def trial := inspect T S (starts I T B a S)

def Correct : Reply S → Prop
  | .ask x _ => Reachable I T B a x
  | .done b => (b = true ↔ Accept I T B a)

theorem trial_correct (hB : SafeReference I B) : Correct I T B a S (trial I T B a S) := by
  unfold trial
  rcases inspect_spec T S (starts I T B a S) with ⟨e,allFail⟩ | ⟨t,ht,eq,ne⟩
  · rw [e]
    change false = true ↔ _
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨X,hx,win⟩
    obtain ⟨t,ht,le⟩ := covered_start I T B a S X hx
    obtain ⟨Y,_,rfl⟩ := real_start I T B a S hB ht
    have hm := (response_mono I T B Y).1
    have tr := walk_trace T S _ hm Dom.bot ⟨0,rfl⟩
    rw [allFail _ ht] at tr
    exact tr.2.trans (transfer T S (response_mono I T B X) hm tr.1 le win)
  · obtain ⟨X,hx,rfl⟩ := real_start I T B a S hB ht
    have tr := walk_trace T S _ (response_mono I T B X).1 Dom.bot ⟨0,rfl⟩
    rw [eq] at tr
    cases e : inspect T S (starts I T B a S) with
    | ask x h =>
      rw [e] at tr
      exact ⟨X,hx,tr⟩
    | done b =>
      rw [e] at tr
      cases b
      · exact False.elim (ne e)
      · exact ⟨fun _ => ⟨X,hx,tr.2.symm⟩,fun _ => rfl⟩

def seen (x : D) : Bool :=
  letI : DecidableEq D := EnumF.decEq
  decide (x ∈ S)

omit [Dom D] in
theorem shorter {x : D} (hx : x ∉ S) :
    above (seen (x::S)) EnumF.all < above (seen S) EnumF.all := by
  letI : DecidableEq D := EnumF.decEq
  have le : seen S ⊑ seen (x::S) := by
    intro y h
    exact decide_eq_true (List.mem_cons_of_mem _ (of_decide_eq_true h))
  have ne : seen S ≠ seen (x::S) := by
    intro e
    have h : seen S x = true := by rw [e]; exact decide_eq_true List.mem_cons_self
    exact hx (of_decide_eq_true h)
  exact (above_step le ne _).2 (EnumF.mem _)

/-- Return the decision and the complete list of inputs used in this branch.
On each restart old tables are discarded, while every requested input stays. -/
def run (S : List D) : Bool × List D :=
  match trial I T B a S with
  | .done b => (b,S)
  | .ask x _hx => run (x::S)
termination_by above (seen S) EnumF.all
decreasing_by exact shorter S _hx

theorem run_spec (hB : SafeReference I B)
    (used : ∀ x ∈ S, Reachable I T B a x) :
    ((run I T B a S).1 = true ↔ Accept I T B a) ∧
      ∀ x ∈ (run I T B a S).2, Reachable I T B a x := by
  induction S using run.induct I T B a with
  | case1 S b he =>
    have h := trial_correct I T B a S hB
    rw [he] at h
    rw [run,he]
    exact ⟨h,used⟩
  | case2 S x hx he ih =>
    have h := trial_correct I T B a S hB
    rw [he] at h
    rw [run,he]
    apply ih
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h
    · exact used y hy

theorem only_reachable (hB : SafeReference I B) :
    ∀ x ∈ (run I T B a []).2, Reachable I T B a x :=
  (run_spec I T B a [] hB (by simp)).2

def check : Bool := someF fun bit => (run I T B bit []).1

theorem check_correct (hB : SafeReference I B) :
    check I T B = true ↔
      ∃ C, FirstReturnExt I B C ∧ T.check (prefixGraph I C) = true := by
  rw [check,someF_iff]
  constructor
  · rintro ⟨bit,h⟩
    obtain ⟨X,_,hw⟩ := (run_spec I T B bit [] hB (by simp)).1.mp h
    exact ⟨X.C,legal_safe_extension hB (legal_and_result T X).1,(wins_iff T X).mp hw⟩
  · rintro ⟨C,hC,h⟩
    obtain ⟨X,e⟩ := exists_ext I B C hB hC
    rw [e] at h
    exact ⟨X.a,(run_spec I T B X.a [] hB (by simp)).1.mpr
      ⟨X,rfl,(wins_iff T X).mpr h⟩⟩

theorem same_max (hB : SafeReference I B) :
    check I T B = Max.check I T B true :=
  Bool.eq_iff_iff.mpr ((check_correct I T B hB).trans (Max.check_correct I T B true hB).symm)

end Subtail.FP.Sparse
