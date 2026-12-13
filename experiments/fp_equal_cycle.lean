import EqualWitness

namespace Subtail.FP.EqualWitness
open RankQuery RankQueryFinishTrace RankQueryCoverage

open scoped Subtail.FP.Overlap

/-- The chain lower bound already applies on this fixed safe fork,
even with the transition table given to the algorithm. -/
theorem required_on_fork {n : Nat}
    (t : Equal.DecisionTree (Equal.Chain n) (Equal.Chain n × Equal.Chain n))
    (correct : ∀ (f g : Equal.Chain n → Equal.Chain n) (hf : Mono f) (hg : Mono g),
      Equal.run t (fun x => (f x,g x)) = true ↔
        Poset.Dominated fork (maps f g hf hg) (ref 0) true 3 4)
    (i : Equal.Chain n) : Equal.Visits i t (fun x => (x,x)) := by
  apply Equal.every_point_visited t _ i
  intro f g hf hg
  exact Bool.eq_iff_iff.mpr ((correct f g hf hg).trans
    ((fork_order f g hf hg).trans (by rw [decide_eq_true_eq]; exact Iff.rfl)))

abbrev lastPos := endpoint (ref 1)

def update (e : Bool) (x : FinishD 6) : (Pos (ref 1) → FinishD 6) → Pos (ref 1) → FinishD 6 :=
  baseStep (finish (cycle 1 e)) true (prefixGraph (cycle 1 e) (ref 1)) x

theorem equations (e : Bool) (x : FinishD 6) (z : Pos (ref 1) → FinishD 6) :
    let out := (update e x z lastPos).2.1
    let prev := (z lastPos).2.1
    out 2 = (prev 3 || prev 4) ∧ out 3 = (prev 2 || (e && x.2.1 5)) ∧ out 4 = x.2.1 1 := by
  have two : ∀ (b : Bool) (p : Fin 6), step (cycle 1 e) p b = some 2 ↔
      b = false ∧ (p = 3 ∨ p = 4) := by cases e <;> decide
  have three : ∀ (b : Bool) (p : Fin 6), step (cycle 1 e) p b = some 3 ↔
      (b = false ∧ p = 2) ∨ (b = true ∧ p = 5 ∧ e = true) := by cases e <;> decide
  have four : ∀ (b : Bool) (p : Fin 6), step (cycle 1 e) p b = some 4 ↔
      b = true ∧ p = 1 := by cases e <;> decide
  let F := update e x z lastPos
  change F.1 2 = _ ∧ F.1 3 = _ ∧ F.1 4 = _
  let r := fun b : Bool => if b then x else z lastPos
  have eq (q : Fin 6) (h : q ≠ 0) :
      F.1 q = true ↔ ∃ b p, step (cycle 1 e) p b = some q ∧ (r b).2.1 p = true := by
    let G := prefixGraph (cycle 1 e) (ref 1)
    let c := G.colour lastPos
    have edge (b : Bool) : redirect true x c (row G z lastPos) (.K b) = r b := by
      cases b <;> rfl
    change (true && (decide (q = 0) || someF (fun b => someF (fun p =>
        (step (cycle 1 e) p b == some q) &&
          (redirect true x c (row G z lastPos) (.K b)).2.1 p)))) = true ↔ _
    simp only [edge,h,decide_false,Bool.false_or,Bool.true_and,someF_iff,Bool.and_eq_true,beq_iff_eq]
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
  all_goals simp only [eq 2 (by decide),eq 3 (by decide),eq 4 (by decide),
    two,three,four,Bool.or_eq_true,Bool.and_eq_true]
  all_goals simp [or_and_right,exists_or,and_assoc,r]

def bound (e : Bool) (x : FinishD 6) (z : Pos (ref 1) → FinishD 6) :=
  let v := (z lastPos).2.1
  let b := x.2.1 1 || (e && x.2.1 5)
  v 2 ⊑ b ∧ v 3 ⊑ b ∧ v 4 ⊑ b

theorem solution (e : Bool) (x : FinishD 6) (z : Pos (ref 1) → FinishD 6)
    (fixed : z lastPos = update e x z lastPos) (le : bound e x z) :
    (z lastPos).1 3 = (x.2.1 1 || (e && x.2.1 5)) ∧ (z lastPos).1 4 = x.2.1 1 := by
  have eq := equations e x z
  dsimp only at eq
  rw [← fixed] at eq
  obtain ⟨h2,h3,h4⟩ := eq
  have clear : (z lastPos).1 3 = (z lastPos).2.1 3 ∧
      (z lastPos).1 4 = (z lastPos).2.1 4 := by
    rw [fixed]
    exact ⟨rfl,rfl⟩
  rw [clear.1,clear.2]
  refine ⟨Dom.anti le.2.1 ?_, h4⟩
  rw [h3,h2,h4]
  exact fun t => Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp t).imp_left
    (fun w => Bool.or_eq_true_iff.mpr (.inr w)))

/-- Induct on the old graph without ever enumerating its function space. -/
theorem finish_ind {k : Nat} (I : Instance k) (B : Reference k) (x : FinishD k)
    (P : (Pos B → FinishD k) → Prop) (Q : (Fin k → Bool) → Prop)
    (init : P Dom.bot)
    (step : ∀ z, P z → P (baseStep (finish I) true (prefixGraph I B) x z))
    (done : ∀ z, z (endpoint B) = baseStep (finish I) true (prefixGraph I B) x z (endpoint B) →
      P z → Q (z (endpoint B)).1) :
    Q (fun q => ((Live.stop I (finish I) B true q).1 x).2.2) := by
  let G := prefixGraph I B
  have h := done (base (finish I) true G x) (base_eq (finish I) true G x _) (mu_ind P init step)
  have values : (fun q => ((Live.stop I (finish I) B true q).1 x).2.2) =
      (base (finish I) true G x (endpoint B)).1 :=
    funext fun q => congrArg (fun y => y.2.2) (Equal.end_value I true x B q)
  exact values.symm ▸ h

/-- On every cut, the stops copy the same bit unless the extra edge
admits an independent witness at state 5. The cycle cannot seed itself. -/
theorem responses (e : Bool) (x : FinishD 6) :
    let I := cycle 1 e
    let bit := fun q => ((Live.stop I (finish I) (ref 1) true q).1 x).2.2
    bit 3 = (x.2.1 1 || (e && x.2.1 5)) ∧ bit 4 = x.2.1 1 := by
  refine finish_ind (cycle 1 e) (ref 1) x (bound e x)
    (fun b => b 3 = (x.2.1 1 || (e && x.2.1 5)) ∧ b 4 = x.2.1 1)
    ⟨Dom.low _,Dom.low _,Dom.low _⟩ ?_ (solution e x)
  intro z h
  obtain ⟨h2,h3,h4⟩ := equations e x z
  change bound e x (update e x z)
  dsimp only [bound]
  rw [h2,h3,h4]
  refine ⟨fun t => (Bool.or_eq_true_iff.mp t).elim h.2.1 h.2.2,?_,?_⟩
  · exact fun t => (Bool.or_eq_true_iff.mp t).elim h.1 (fun w => Bool.or_eq_true_iff.mpr (.inr w))
  · exact fun w => Bool.or_eq_true_iff.mpr (.inl w)

theorem order_bits {k : Nat} (I : Instance k) (B : Reference k) (q p : Fin k) :
    let s := Live.stop I (finish I) B true
    s q ⊑ s p ↔ ∀ x, ((s q).1 x).2.2 ⊑ ((s p).1 x).2.2 := by
  intro s
  refine ⟨fun h x => (h.1 x).2.2,fun h => ?_⟩
  have le (x) : (s q).1 x ⊑ (s p).1 x := by
    have b := h x
    unfold s at *
    rw [Equal.end_value I true x B q] at b ⊢
    exact ⟨Dom.low _,Dom.low _,b⟩
  exact ⟨le,le⟩

theorem direction (e : Bool) :
    let I := cycle 1 e
    let s := Live.stop I (finish I) (ref 1) true
    s 4 ⊑ s 3 ∧ (s 3 ⊑ s 4 ↔ e = false) := by
  have h34 := order_bits (cycle 1 e) (ref 1) 3 4
  have h43 := order_bits (cycle 1 e) (ref 1) 4 3
  have bit := responses e
  dsimp only at h34 h43 bit ⊢
  rw [h43,h34]
  constructor
  · intro x
    rw [(bit x).1,(bit x).2]
    exact fun h => Bool.or_eq_true_iff.mpr (.inl h)
  · constructor
    · intro h
      have le := h (Equal.singletonG 5)
      rw [(bit (Equal.singletonG 5)).1,(bit (Equal.singletonG 5)).2] at le
      cases e
      · rfl
      · exact Bool.noConfusion (le rfl)
    · rintro rfl x
      rw [(bit x).1,(bit x).2]
      simp [Dom.refl]

#print axioms fork_order
#print axioms required_on_fork
#print axioms direction
#print axioms cycle_safe
#print axioms cycle_legal
#print axioms responses
end Subtail.FP.EqualWitness
