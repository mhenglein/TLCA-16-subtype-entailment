import Subtail.FPScan
import Subtail.RankQueryFinishTrace

/-! Finish is ordinary finite reachability. The first bit per control permits
the empty walk. The second also requires the current vertex to be a legal
destination, so an incoming transition can inspect it directly. -/
namespace Subtail.FP

open RankQuery RankQueryFinishFacts RankQueryFinishTrace

variable {k : Nat}

abbrev FinishD (k : Nat) := (Fin k → Bool) × ((Fin k → Bool) × Bool)

def finishClear (I : Instance k) (c : Colour k) (q : Fin k) : Bool :=
  !c.isEnd && !I.bad.get q && !(I.flags.get q).get q && !c.mask.get q

def finishU (I : Instance k) (c : Colour k)
    (z : Label → FinishD k) : Fin k → Bool := fun q =>
    !c.isEnd &&
      (decide (q = I.initial) ||
        someF (fun a =>
          someF (fun p =>
            (step I p a == some q) && (z (.K a)).2.1 p)))

def finishG (I : Instance k) (c : Colour k)
    (z : Label → FinishD k) : Fin k → Bool :=
  fun q => finishClear I c q && finishU I c z q

def finishRule (I : Instance k) (c : Colour k)
    (z : Label → FinishD k) : FinishD k :=
  (finishU I c z, (finishG I c z, (z .F).1 c.state))

theorem finishU_mono (I : Instance k) (c : Colour k) :
    Mono (finishU I c) := by
  intro z w h q hq
  simp only [finishU, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hq ⊢
  rcases hq with ⟨hc, hq | hq⟩
  · exact ⟨hc, Or.inl hq⟩
  · refine ⟨hc, Or.inr ?_⟩
    simp only [someF_iff] at hq ⊢
    obtain ⟨a, p, hp⟩ := hq
    simp only [Bool.and_eq_true] at hp ⊢
    refine ⟨a, p, hp.1, ?_⟩
    exact (h (.K a)).2.1 p hp.2

theorem finishRule_mono (I : Instance k) (c : Colour k) :
    Mono (finishRule I c) := by
  intro z w h
  dsimp [finishRule]
  refine ⟨?_, ?_, ?_⟩
  · exact finishU_mono I c h
  · intro q hq
    apply Bool.and_eq_true_iff.mpr
    exact ⟨(Bool.and_eq_true_iff.mp hq).1,
      (finishU_mono I c h q) ((Bool.and_eq_true_iff.mp hq).2)⟩
  · exact (h .F).1 c.state

def finish (I : Instance k) : Test k (FinishD k) where
  rule := finishRule I
  mono := finishRule_mono I
  ok := fun z => z.2.2
  up := by intro z w h; exact h.2.2

def finishReach (I : Instance k) (q0 : Fin k) (G : Graph k)
    (q : Fin k) (i : At G) : Prop :=
  ∃ v : At G, Run G (finishObserver I q0) (i,q) (v,I.initial)

theorem run_append {G : Graph k} {O : Observer k}
    {x y z : Node G O} (hx : Allowed G O x) (hxy : Step G O x y)
    (hyz : Run G O y z) : Run G O x z := by
  induction hyz with
  | refl hy => exact Run.step (Run.refl hx) hxy
  | step _ hs ih => exact Run.step ih hs

def finishInvariant (I : Instance k) (q0 : Fin k)
    (G : Graph k) (w : At G → FinishD k) : Prop :=
    (∀ i q, (w i).2.1 q = true →
      finishClear I (G.colour i) q = true ∧ (w i).1 q = true) ∧
    (∀ i q, (w i).1 q = true → finishReach I q0 G q i)

theorem finish_invariant_step (I : Instance k)
    (q0 : Fin k) (G : Graph k) (w : At G → FinishD k)
    (hw : finishInvariant I q0 G w) :
    finishInvariant I q0 G ((finish I).sys G w) := by
  constructor
  · intro i q hq
    have hq' : finishClear I (G.colour i) q = true ∧
        finishU I (G.colour i) (row G w i) q = true := by
      simpa [Test.sys, finishRule, finishG] using
        (Bool.and_eq_true_iff.mp hq)
    exact ⟨hq'.1, hq'.2⟩
  · intro i q hq
    have hq' : (G.colour i).isEnd = false ∧
        (q = I.initial ∨
          ∃ a p, step I p a = some q ∧
            (row G w i (.K a)).2.1 p = true) := by
      simpa [Test.sys, finish, finishRule, finishU, Bool.and_eq_true_iff,
        Bool.or_eq_true_iff, decide_eq_true_eq, Bool.not_eq_true'] using hq
    rcases hq' with ⟨hi, rfl | ⟨a, p, hstep, hdest⟩⟩
    · exact ⟨i, Run.refl ((finish_allowed_iff I q0 G (i,I.initial)).mpr hi)⟩
    · cases he : G.edge i (.K a) with
      | none => simp [row, he] at hdest
      | some j =>
        have hj : (w j).2.1 p = true := by simpa [row, he] using hdest
        have hguard := hw.1 j p hj
        have hreach := hw.2 j p hguard.2
        have hclear : finishClear I (G.colour j) p = true := hguard.1
        have hclear' : (((G.colour j).isEnd = false ∧ I.bad.get p = false) ∧
            (I.flags.get p).get p = false) ∧ (G.colour j).mask.get p = false := by
          simpa [finishClear, Bool.and_eq_true_iff, Bool.not_eq_true'] using hclear
        have hs : Step G (finishObserver I q0) (i,q) (j,p) :=
          (finish_step_iff I q0 G (i,q) (j,p)).mpr
            ⟨a, he, hclear'.1.1.1, hstep, hclear'.1.1.2, hclear'.1.2, hclear'.2⟩
        have hstart : Allowed G (finishObserver I q0) (i,q) :=
          (finish_allowed_iff I q0 G (i,q)).mpr hi
        obtain ⟨v,hv⟩ := hreach
        exact ⟨v, run_append hstart hs hv⟩

theorem finish_value_reach (I : Instance k) (B : Reference k) (q0 : Fin k) :
    ∀ i q, ((finish I).value (prefixGraph I B) i).1 q = true →
      finishReach I q0 (prefixGraph I B) q i := by
  let G := prefixGraph I B
  let f := (finish I).sys G
  have hinv : finishInvariant I q0 G ((finish I).value G) := by
    apply (mu_ind (f := f) (finishInvariant I q0 G))
    · constructor
      · intro i q hq; cases hq
      · intro i q hq; cases hq
    · intro w hw
      exact finish_invariant_step I q0 G w hw
  exact hinv.2

theorem finish_value_initial (I : Instance k) (q0 : Fin k)
    (G : Graph k) {i : At G}
    (hi : Allowed G (finishObserver I q0) (i,I.initial)) :
    ((finish I).value G i).1 I.initial = true := by
  have hn := (finish_allowed_iff I q0 G (i,I.initial)).mp hi
  have hv := congrArg (fun d : FinishD k => d.1 I.initial)
    ((finish I).value_eq G i)
  rw [hv]
  simp [finish, finishRule, finishU, hn]

theorem finish_run_back (I : Instance k) (q0 : Fin k)
    (G : Graph k) {x y : Node G (finishObserver I q0)}
    (hr : Run G (finishObserver I q0) x y) :
    ((finish I).value G y.1).1 y.2 = true →
      ((finish I).value G x.1).1 x.2 = true := by
  induction hr with
  | refl ha => exact fun h => h
  | @step y z hy hs ih =>
      intro hz
      apply ih
      obtain ⟨a, he, hend, hstep, hbad, hdiag, hmask⟩ :=
        (finish_step_iff I q0 G y z).mp hs
      have hgz : ((finish I).value G z.1).2.1 z.2 = true := by
        have hvz := congrArg (fun d : FinishD k => d.2.1 z.2)
          ((finish I).value_eq G z.1)
        rw [hvz]
        apply Bool.and_eq_true_iff.mpr
        have hc : finishClear I (G.colour z.1) z.2 = true := by
          simpa [finishClear, Bool.and_eq_true_iff, Bool.not_eq_true'] using
            ⟨⟨⟨hend, hbad⟩, hdiag⟩, hmask⟩
        have eq := congrArg (fun d : FinishD k => d.1 z.2) ((finish I).value_eq G z.1)
        rw [eq] at hz
        exact ⟨hc, hz⟩
      have hyallow := allowed_target_of_run hy
      have hyn := (finish_allowed_iff I q0 G y).mp hyallow
      have hrow : row G ((finish I).value G) y.1 (.K a) =
          (finish I).value G z.1 := by
        simp [row, he]
      have hvy := congrArg (fun d : FinishD k => d.1 y.2)
        ((finish I).value_eq G y.1)
      rw [hvy]
      change finishU I (G.colour y.1)
        (row G ((finish I).value G) y.1) y.2 = true
      simp only [finishU, Bool.and_eq_true_iff, Bool.or_eq_true_iff,
        Bool.not_eq_true']
      refine ⟨hyn, Or.inr ?_⟩
      apply someF_iff.mpr
      refine ⟨a, ?_⟩
      apply someF_iff.mpr
      refine ⟨z.2, ?_⟩
      apply Bool.and_eq_true_iff.mpr
      exact ⟨beq_iff_eq.mpr hstep, by rw [hrow]; exact hgz⟩

theorem finish_reach_value (I : Instance k) (B : Reference k) (q0 : Fin k)
    {i : At (prefixGraph I B)} {q : Fin k}
    (h : finishReach I q0 (prefixGraph I B) q i) :
    ((finish I).value (prefixGraph I B) i).1 q = true := by
  obtain ⟨v, hr⟩ := h
  exact finish_run_back I q0 (prefixGraph I B) hr
    (finish_value_initial I q0 (prefixGraph I B)
      (allowed_target_of_run hr))

theorem finish_value_iff (I : Instance k) (B : Reference k) (q0 : Fin k)
    (i : At (prefixGraph I B)) (q : Fin k) :
    ((finish I).value (prefixGraph I B) i).1 q = true ↔
      finishReach I q0 (prefixGraph I B) q i := by
  constructor
  · exact finish_value_reach I B q0 i q
  · exact finish_reach_value I B q0

theorem finish_iff (I : Instance k) (B : Reference k) :
    (finish I).check (prefixGraph I B) = true ↔
      Sat (prefixGraph I B) (finishQuery I) := by
  rw [Test.check_prefix]
  change ((finish I).value (prefixGraph I B)
      (RankQueryFinishTrace.endpoint B)).2.2 = true ↔ _
  have hv := congrArg (fun d : FinishD k => d.2.2)
    ((finish I).value_eq (prefixGraph I B)
      (RankQueryFinishTrace.endpoint B))
  rw [hv]
  change ((row (prefixGraph I B) ((finish I).value (prefixGraph I B))
      (RankQueryFinishTrace.endpoint B) .F).1
        (B.label B.word.length) = true) ↔ _
  have hrow : row (prefixGraph I B) ((finish I).value (prefixGraph I B))
      (RankQueryFinishTrace.endpoint B) .F =
      (finish I).value (prefixGraph I B) (RankQueryFinishTrace.parent B) := by
    unfold row
    rw [end_edge]
    rfl
  rw [hrow]
  rw [finish_value_iff I B (B.label B.word.length)
    (RankQueryFinishTrace.parent B)
    (B.label B.word.length)]
  exact (sat_finish_iff_run I B).symm

end Subtail.FP
