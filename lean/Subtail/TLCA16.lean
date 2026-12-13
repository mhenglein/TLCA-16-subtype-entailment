import Subtail.ExplicitTopDecision

/-!
# Subtype entailment on labelled trees

A path stops at its first leaf. Recording that leaf at every longer address
gives a total labelling, including for trees with infinite branches.
The subtype order is the greatest relation respecting the root rule.
-/
namespace Subtail.TLCA16

open ExplicitTopDecision (Expr Input)

inductive Label where
  | bot
  | prod
  | top

structure Tree where
  label : Word → Label
  bot : ∀ u v, label u = .bot → label (u ++ v) = .bot
  top : ∀ u v, label u = .top → label (u ++ v) = .top

def branch (t : Tree) (a : Bool) : Tree where
  label w := t.label (a :: w)
  bot u v := t.bot (a :: u) v
  top u v := t.top (a :: u) v

def RootRule (R : Tree → Tree → Prop) : Prop :=
  ∀ s t, R s t → s.label [] = .bot ∨ t.label [] = .top ∨
    (s.label [] = .prod ∧ t.label [] = .prod ∧ ∀ a, R (branch s a) (branch t a))

def Below (s t : Tree) : Prop := ∃ R, RootRule R ∧ R s t

def Ordered (a b : Label) : Prop := a = .bot ∨ b = .top ∨ a = b

theorem below_iff (s t : Tree) :
    Below s t ↔ ∀ w, Ordered (s.label w) (t.label w) := by
  constructor
  · rintro ⟨R, step, h⟩ w
    induction w generalizing s t with
    | nil =>
      rcases step s t h with hs | ht | ⟨hs, ht, _⟩
      · exact .inl hs
      · exact .inr (.inl ht)
      · exact .inr (.inr (hs.trans ht.symm))
    | cons a w ih =>
      rcases step s t h with hs | ht | ⟨_, _, children⟩
      · exact .inl (s.bot [] _ hs)
      · exact .inr (.inl (t.top [] _ ht))
      · exact ih _ _ (children a)
  · intro h
    refine ⟨fun x y => ∀ w, Ordered (x.label w) (y.label w), ?_, h⟩
    intro x y hxy
    rcases hxy [] with hb | ht | same
    · exact .inl hb
    · exact .inr (.inl ht)
    · generalize hx : x.label [] = a at *
      cases a with
      | bot => exact .inl rfl
      | top => exact .inr (.inl (same.symm))
      | prod => exact .inr (.inr ⟨rfl, same.symm, fun a w => hxy (a :: w)⟩)

def leaf (a : Label) : Tree := ⟨fun _ => a, fun _ _ h => h, fun _ _ h => h⟩

def product (l r : Tree) : Tree where
  label
    | [] => .prod
    | false :: w => l.label w
    | true :: w => r.label w
  bot u v := by
    match u with
    | [] => intro h; cases h
    | false :: w => exact l.bot w v
    | true :: w => exact r.bot w v
  top u v := by
    match u with
    | [] => intro h; cases h
    | false :: w => exact l.top w v
    | true :: w => exact r.top w v

variable {n : Nat}

def eval (ρ : Fin n → Tree) : Expr n → Tree
  | .var x => ρ x
  | .bot => leaf .bot
  | .top => leaf .top
  | .prod l r => product (eval ρ l) (eval ρ r)

def Entails (G : Input n) (s t : Expr n) : Prop :=
  ∀ ρ : Fin n → Tree, (∀ c ∈ G, Below (eval ρ c.1) (eval ρ c.2)) →
    Below (eval ρ s) (eval ρ t)

def positive (t : Tree) : TreeSemantics.Tree :=
  ⟨fun w => t.label w ≠ .bot, fun u v h hu => h (t.bot u v hu)⟩

def negative (t : Tree) : TreeSemantics.Tree :=
  ⟨fun w => t.label w ≠ .top, fun u v h hu => h (t.top u v hu)⟩

theorem cover (t : Tree) (w : Word) : (positive t).nodes w ∨ (negative t).nodes w := by
  change t.label w ≠ .bot ∨ t.label w ≠ .top
  cases t.label w <;> simp

/-- Recover a labelled tree from any covering pair, with no regularity assumption. -/
theorem realize (P Q : TreeSemantics.Tree) (h : ∀ w, P.nodes w ∨ Q.nodes w) :
    ∃ t, positive t = P ∧ negative t = Q := by
  classical
  let f : Word → Label := fun w => if P.nodes w then
    (if Q.nodes w then .prod else .top) else .bot
  have hb (w) : f w = .bot ↔ ¬ P.nodes w := by
    by_cases hp : P.nodes w <;> by_cases hq : Q.nodes w <;> simp [f, hp, hq]
  have ht (w) : f w = .top ↔ ¬ Q.nodes w := by
    by_cases hp : P.nodes w
    · by_cases hq : Q.nodes w <;> simp [f, hp, hq]
    · simp [f, hp, (h w).resolve_left hp]
  let t : Tree := ⟨f, fun u v hu => (hb _).mpr (mt (P.closed u v) ((hb u).mp hu)),
    fun u v hu => (ht _).mpr (mt (Q.closed u v) ((ht u).mp hu))⟩
  refine ⟨t, ?_, ?_⟩
  · apply ExpressionNormalization.tree_eq_of_below
    · exact fun w hw => Classical.byContradiction fun hn => hw ((hb w).mpr hn)
    · exact fun w hw he => (hb w).mp he hw
  · apply ExpressionNormalization.tree_eq_of_below
    · exact fun w hw => Classical.byContradiction fun hn => hw ((ht w).mpr hn)
    · exact fun w hw he => (ht w).mp he hw

theorem observations (ρ : Fin n → Tree) (e : Expr n) (w : Word) :
    ((ExplicitTopDecision.observe false (positive ∘ ρ) e).nodes w ↔ (eval ρ e).label w ≠ .bot) ∧
    ((ExplicitTopDecision.observe true (negative ∘ ρ) e).nodes w ↔ (eval ρ e).label w ≠ .top) := by
  induction e generalizing w with
  | var x => exact ⟨Iff.rfl, Iff.rfl⟩
  | bot | top => simp [ExplicitTopDecision.observe, ExplicitTopDecision.full,
      TreeSemantics.bottom, eval, leaf]
  | prod l r hl hr =>
    match w with
    | [] => simp [eval, product, ExplicitTopDecision.observe]
    | false :: v => exact hl v
    | true :: v => exact hr v

theorem eval_below (ρ : Fin n → Tree) (s t : Expr n) :
    Below (eval ρ s) (eval ρ t) ↔ ExplicitTopDecision.Le (positive ∘ ρ) (negative ∘ ρ) s t := by
  have labels (a b : Label) : Ordered a b ↔
      (a ≠ .bot → b ≠ .bot) ∧ (b ≠ .top → a ≠ .top) := by
    cases a <;> cases b <;> simp [Ordered]
  simp only [below_iff, labels, forall_and, ExplicitTopDecision.Le,
    TreeSemantics.Below, (observations ρ _ _).1, (observations ρ _ _).2]

theorem entails_iff (G : Input n) (s t : Expr n) :
    Entails G s t ↔ ExplicitTopDecision.Entails G s t := by
  constructor
  · intro he P Q h hm
    have existsTree := fun x => realize (P x) (Q x) (h x)
    let ρ := fun x => Classical.choose (existsTree x)
    have hp : positive ∘ ρ = P := funext fun x => (Classical.choose_spec (existsTree x)).1
    have hq : negative ∘ ρ = Q := funext fun x => (Classical.choose_spec (existsTree x)).2
    rw [← hp, ← hq] at hm ⊢
    exact (eval_below ρ s t).mp (he ρ fun c hc => (eval_below ρ _ _).mpr (hm c hc))
  · intro he ρ hm
    exact (eval_below ρ s t).mpr (he _ _ (fun x => cover (ρ x))
      fun c hc => (eval_below ρ _ _).mp (hm c hc))

/-- TLCA 16 for a covariant binary constructor, including infinite trees. -/
theorem entailsCheck_correct (G : Input n) (s t : Expr n) :
    ExplicitTopDecision.entailsCheck G s t = true ↔ Entails G s t :=
  (ExplicitTopDecision.entailsCheck_correct G s t).trans (entails_iff G s t).symm

end Subtail.TLCA16
