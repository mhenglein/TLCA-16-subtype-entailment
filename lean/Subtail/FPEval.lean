import Subtail.FPCut

/-! Reading the two result tables on the actual first-return graph. -/
namespace Subtail.FP
open RankQuery RankQueryCoverage RankQueryFinishTrace
open RankQuerySound (extRef extRef_getElem? extRef_label_add stateAt)
variable {k : Nat} {I : Instance k} {B : Reference k} {D : Type} [Dom D] [EnumF D]
variable (T : Test k D) (E : Ext I B)

def origin (j : Pos E.C) : Pos B :=
  ⟨E.cur j.val, Nat.lt_succ_of_le (E.cur_le (Nat.le_of_lt_succ j.isLt))⟩

theorem freshF (x : D) (j : Pos E.C) (hj : B.word.length < j.val) :
    readCut E x (vals T E x) j .F =
      old T E.a x (oldColour I B (origin E j)) (rows I T B E.a (origin E j) x) := by
  rw [read_old_edge E _ _ (origin E j)
      (E.edge_F_fresh hj (Nat.le_of_lt_succ j.isLt)), vals_old]
  exact base_eq T E.a (prefixGraph I B) x (origin E j)

theorem val_end (x : D) :
    vals T E x (endpoint E.C) =
      (lastT I T (oldColour I B (endpoint B)) E.a (E.C.label E.N)
        (rows I T B E.a (endpoint B))).1 x := by
  have ho : origin E (endpoint E.C) = endpoint B := Fin.ext E.cur_N
  have hc : (prefixGraph I E.C).colour (endpoint E.C) =
      RankQueryCompiler.freshMap I (E.C.label E.N) none (oldColour I B (endpoint B)) := by
    have eq := E.colC_fresh E.m_lt_N (Nat.le_refl _)
    rw [E.cur_N, E.word_none] at eq
    exact eq
  rw [vals_eq, cut, hc]
  apply congrArg (T.rule _)
  funext l
  cases l with
  | F => rw [freshF T E x _ E.m_lt_N, ho]; rfl
  | S =>
    have hn : (prefixGraph I E.C).edge (endpoint E.C) .S = none := by
      simp [prefixGraph, endpoint]
    simp only [readCut, hn, lastRow]
  | K b =>
    have h := E.edge_K_N b
    by_cases he : b = E.a
    · rw [if_pos he] at h
      simp only [lastRow, if_pos he]
      exact read_entrance E _ _ h
    · rw [if_neg he] at h
      simp only [lastRow, if_neg he]
      rw [read_old_edge E _ _ (adv B (endpoint B) b) h, vals_old]
      rfl

theorem val_more (x : D) (j : Pos E.C) (hj : B.word.length < j.val)
    (hn : j.val < E.N) {b : Bool} (hb : E.C.word[j.val]? = some b) :
    vals T E x j =
      T.rule (RankQueryCompiler.freshMap I (E.C.label j.val) (some b)
        (oldColour I B (origin E j)))
        (nextRow b (vals T E x ⟨j.val+1,Nat.succ_lt_succ hn⟩)
          (old T E.a x (oldColour I B (origin E j)) (rows I T B E.a (origin E j) x))
          (rows I T B E.a (origin E j) x)) := by
  have hc : (prefixGraph I E.C).colour j =
      RankQueryCompiler.freshMap I (E.C.label j.val) (some b)
        (oldColour I B (origin E j)) := by
    have eq := E.colC_fresh hj (Nat.le_of_lt hn)
    rw [hb] at eq
    exact eq
  rw [vals_eq, cut, hc]
  apply congrArg (T.rule _)
  funext l
  cases l with
  | F => exact freshF T E x j hj
  | S => exact read_forward E _ _ hj hn (by rw [E.edge_S, if_pos hn])
  | K d =>
    have h := E.edge_K_fresh hj hn d
    rw [hb] at h
    by_cases he : d = b
    · subst d
      rw [if_pos rfl] at h
      simp only [nextRow, ↓reduceIte]
      exact read_forward E _ _ hj hn h
    · rw [if_neg (by simp [Ne.symm he])] at h
      simp only [nextRow, if_neg he]
      rw [read_old_edge E _ _ (adv B (origin E j) d) h, vals_old]
      rfl

theorem pair_values {rest : List (Bool × Fin k)} (j : Pos E.C)
    (hj : B.word.length < j.val) (n : Nat) (hn : j.val = B.word.length + n)
    (hr : E.ext.drop n = rest) :
    Tail I B (origin E j) (E.C.label j.val) rest ∧
    pair I T B E.a (origin E j) (E.C.label j.val) rest =
      (fun x => vals T E x j, fun x => vals T E x (endpoint E.C)) := by
  have hlen : E.N = B.word.length + E.ext.length := RankQuerySound.extRef_length B E.ext
  have clean (i : Pos E.C) (hi : B.word.length < i.val) :
      clear I (oldColour I B (origin E i)) (E.C.label i.val) = true := by
    have hle := Nat.le_of_lt_succ i.isLt
    change (!(I.bad.get (E.C.label i.val)) && !((I.flags.get (E.C.label i.val)).get (E.C.label i.val)) &&
      !((mask I B (E.cur i.val)).get (E.C.label i.val))) = true
    simp [E.bad_false hle, E.diag_false hi hle, E.maskB_cur_false hi hle]
  induction rest generalizing j n with
  | nil =>
    have h := List.drop_eq_nil_iff.mp hr
    have hj' : j.val ≤ E.N := Nat.le_of_lt_succ j.isLt
    have eq : j = endpoint E.C := Fin.ext (show j.val = E.N by omega)
    subst j
    have ho : origin E (endpoint E.C) = endpoint B := Fin.ext E.cur_N
    have cl := clean _ hj
    rw [ho] at cl
    rw [ho, pair]
    refine ⟨.last cl, ?_⟩
    exact Prod.ext (funext fun x => (val_end T E x).symm)
      (funext fun x => (val_end T E x).symm)
  | cons bp rest ih =>
    obtain ⟨b,p⟩ := bp
    have atn : E.ext[n]? = some (b,p) := by
      have := congrArg List.head? hr
      simpa using this
    have lt := (List.getElem?_eq_some_iff.mp atn).1
    have ltj : j.val < E.N := by omega
    let j' : Pos E.C := ⟨j.val+1, Nat.succ_lt_succ ltj⟩
    have hb : E.C.word[j.val]? = some b := by
      rw [hn, extRef_getElem?, List.getElem?_map, atn]; rfl
    have hp : E.C.label j'.val = p := by
      change E.C.label (j.val+1) = p
      rw [hn, Nat.add_assoc, extRef_label_add, RankQuerySound.stateAt_succ? _ _ atn]
    have ho : origin E j' = adv B (origin E j) b :=
      Fin.ext (E.cur_succ (Nat.le_of_lt hj) hb)
    have tail : E.ext.drop (n+1) = rest := by
      rw [← List.drop_drop, hr]; rfl
    have eq := ih j' (Nat.lt_succ_of_lt hj) (n+1) (by simp [j',hn,Nat.add_assoc]) tail
    rw [ho, hp] at eq
    have ne : (origin E j).val ≠ B.word.length := Nat.ne_of_lt (E.cur_lt hj ltj)
    have st := E.step_label hb
    change step I (E.C.label j'.val) b = _ at st
    rw [hp] at st
    refine ⟨.more ne (clean j hj) st eq.1, ?_⟩
    rw [pair, eq.2]
    exact Prod.ext (funext fun x => (val_more T E x j hj ltj hb).symm) rfl

theorem legal_and_result :
    Legal I B E.a E.p E.rest ∧
    result I T B E.a E.p E.rest =
      (fun x => vals T E x (first E), fun x => vals T E x (endpoint E.C)) := by
  have h := pair_values T E (rest := E.rest) (first E)
    (Nat.lt_succ_self _) 1 rfl rfl
  have ho : origin E (first E) = adv B (parent B) E.a := Fin.ext E.cur_first
  have hp : E.C.label (first E).val = E.p := E.label_m1
  rw [ho, hp] at h
  have st := E.step_label E.word_m
  rw [E.label_m1, E.label_le (Nat.le_refl _)] at st
  exact ⟨⟨st,h.1⟩,h.2⟩

theorem result_eq :
    result I T B E.a E.p E.rest =
      (fun x => vals T E x (first E), fun x => vals T E x (endpoint E.C)) :=
  (legal_and_result T E).2

theorem wins_iff :
    wins T (result I T B E.a E.p E.rest) = true ↔
      T.check (prefixGraph I E.C) = true := by
  rw [Test.check_prefix, feedback_eq T E, result_eq T E]; rfl

theorem lower_wins {s : PairT D} (h : s ⊑ result I T B E.a E.p E.rest)
    (hw : wins T s = true) : T.check (prefixGraph I E.C) = true := by
  rw [← wins_iff T E, result_eq T E]
  rw [result_eq T E] at h
  have hm : Mono (vals T E) := fun {_ _} hx =>
    mu_mono (fun {_ _} hv => cut_mono T E (Dom.refl _) hv)
      (fun {_ _} hv => cut_mono T E (Dom.refl _) hv)
      (fun _ => cut_mono T E hx (Dom.refl _))
  let R := fun x => vals T E x (first E)
  have hr : Mono R := fun {_ _} hx => hm hx _
  have hb : mu s.1 ⊑ mu R := mu_bound fun x hx =>
    Dom.trans (h.1 x) (Dom.trans (hr hx) (sub_of_eq (mu_eq hr).symm))
  exact T.up (Dom.trans (h.2 _) (hm hb _)) hw

/-- Uniform endpoint preimage. The test on the left has no dependence on B.
The right side quantifies one entire labelled extension. -/
theorem pre_correct (I : Instance k) (T : Test k D) (B : Reference k)
    (hB : SafeReference I B) :
    (pre I T).check (prefixGraph I B) = true ↔
      ∃ C, FirstReturnExt I B C ∧ T.check (prefixGraph I C) = true := by
  rw [pre_iff]
  constructor
  · rintro ⟨a,p,s,st,hit,hw⟩
    obtain ⟨rest,ht,le⟩ := valid I T B _ _ _ _ hit
    have hL : Legal I B a p rest := ⟨st,ht⟩
    have he := legal_safe_extension hB hL
    let X : Ext I B := ⟨a,p,rest,hB.nonempty,he.firstReturn,he.safe⟩
    exact ⟨X.C,he,lower_wins T X le hw⟩
  · rintro ⟨C,hC,hcheck⟩
    obtain ⟨X,e⟩ := exists_ext I B C hB hC
    rw [e] at hcheck
    have hl := (legal_and_result T X).1
    exact ⟨X.a,X.p,result I T B X.a X.p X.rest,hl.1,
      exact_pair I T B X.a hl.2,(wins_iff T X).mpr hcheck⟩

end Subtail.FP
