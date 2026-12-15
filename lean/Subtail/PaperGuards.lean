import Subtail.PaperTrees

/-! Proposition 12.1, the semantic part of the constant-free reduction. -/
namespace Subtail.PaperGuards
open PaperTrees ExpressionNormalization

noncomputable def omegaTree : Tree := prune (TLCA16.leaf .prod)

theorem omega_equation (X : Tree) : X = product X X ↔ X = omegaTree := by
  constructor
  · intro h
    have e : totalize X = TLCA16.product (totalize X) (totalize X) :=
      (congrArg totalize h).trans (totalize_product _ _)
    have all (w : Word) : (totalize X).label w = .prod := by
      induction w with
      | nil => rw [e]; rfl
      | cons a w ih => rw [e]; cases a <;> exact ih
    exact (prune_totalize X).symm.trans
      (congrArg prune (label_ext (T := TLCA16.leaf .prod) (funext all)))
  · rintro rfl
    exact split (T := TLCA16.leaf .prod) rfl

def Guarded (X : Tree) := ∀ w, ¬ H X w

theorem guard_iff (X : Tree) : Below X omegaTree ↔ Guarded X := by
  rw [below_ph]
  have h : totalize omegaTree = TLCA16.leaf .prod := totalize_prune _
  constructor
  · intro he w hw
    have ht := he.2 w hw
    rw [H,h] at ht
    cases ht
  · intro g
    refine ⟨fun w _ => ?_, fun w hw => (g w hw).elim⟩
    change (totalize omegaTree).label w ≠ .bot
    rw [h]; intro e; cases e

theorem guarded_below {X Y : Tree} (hx : Guarded X) :
    Below X Y ↔ TreeSemantics.Below (P X) (P Y) :=
  (below_ph X Y).trans ⟨And.left, fun h => ⟨h, fun w hw => (hx w hw).elim⟩⟩

theorem guarded_product {X Y : Tree} (hx : Guarded X) (hy : Guarded Y) :
    Guarded (product X Y) := by
  intro w
  rw [H,totalize_product]
  match w with
  | [] => intro e; cases e
  | false :: u => exact hx u
  | true :: u => exact hy u

theorem positive_product (X Y : Tree) :
    P (product X Y) = TreeSemantics.product (P X) (P Y) := by
  apply tree_eq_of_below
  · intro w hw
    rw [P,totalize_product] at hw
    match w with
    | [] => trivial
    | false :: _ | true :: _ => exact hw
  · intro w hw
    rw [P,totalize_product]
    match w with
    | [] => intro e; cases e
    | false :: _ | true :: _ => exact hw

theorem guarded_eq {X Y : Tree} (hx : Guarded X) (hy : Guarded Y) :
    X = Y ↔ P X = P Y := by
  refine ⟨congrArg P, fun h => antisymm ((guarded_below hx).mpr ?_)
    ((guarded_below hy).mpr ?_)⟩ <;> rw [h] <;> exact fun _ a => a

variable {n : Nat}

/-- The extra name is separate from all original and auxiliary names.
Each product occurrence contributes one equation. -/
def Target (G : Input n) (s t : Expr n) : Prop :=
  let R := naming G s t
  ∀ (ω : Tree) (ρ : Fin R.total → Tree), ω = product ω ω →
    (∀ x, Below (ρ x) ω) →
    (∀ j, ρ (R.slot j) = product (ρ (R.ref (R.pairs.get j).1))
      (ρ (R.ref (R.pairs.get j).2))) →
    (∀ c ∈ G, Below (ρ (R.ref c.1)) (ρ (R.ref c.2))) →
    Below (ρ (R.ref s)) (ρ (R.ref t))

theorem guarded_realization (A : TreeSemantics.Tree) :
    ∃ X, Guarded X ∧ P X = A := by
  obtain ⟨X,hx,h,_⟩ := realize_ph A (fun _ => False) (fun _ _ f => f) (fun _ f => f.elim)
  exact ⟨X,fun w => by rw [h]; exact id,hx⟩

theorem constant_free (G : Input n) (s t : Expr n) (hf : (naming G s t).botUsed = false) :
    ExprEntails G s t ↔ Target G s t := by
  rw [normalize_entails_iff]
  let R := naming G s t
  constructor
  · intro h ω ρ he hg heq hi
    have guards (x) : Guarded (ρ x) :=
      (guard_iff _).mp ((omega_equation ω).mp he ▸ hg x)
    have slot (j) := congrArg P (heq j)
    apply (guarded_below (guards _)).mpr
    apply h (P ∘ ρ)
    intro c hc
    rcases List.mem_append.mp hc with hd | hi'
    · simp only [Naming.definitions, hf, Bool.false_eq_true, if_false, List.nil_append,
        List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hd
      obtain ⟨j,_,rfl | rfl⟩ := hd
      · intro w hw
        have eq := (slot j).trans (positive_product _ _)
        exact (congrArg (fun X : TreeSemantics.Tree => X.nodes w) eq).mp hw
      · intro w hw
        have eq := (slot j).trans (positive_product _ _)
        exact (congrArg (fun X : TreeSemantics.Tree => X.nodes w) eq).mpr hw
    · obtain ⟨c,hmem,rfl⟩ := List.mem_map.mp hi'
      exact (guarded_below (guards _)).mp (hi c hmem)
  · intro h η hm
    let ρ := fun x => Classical.choose (guarded_realization (η x))
    have g (x) : Guarded (ρ x) := (Classical.choose_spec (guarded_realization (η x))).1
    have p (x) : P (ρ x) = η x := (Classical.choose_spec (guarded_realization (η x))).2
    have cmp (x y) : Below (ρ x) (ρ y) ↔ TreeSemantics.Below (η x) (η y) := by
      rw [guarded_below (g x),p,p]
    apply (cmp _ _).mp
    apply h omegaTree ρ ((omega_equation _).mpr rfl) (fun x => (guard_iff _).mpr (g x))
    · intro j
      rw [guarded_eq (g _) (guarded_product (g _) (g _)),positive_product,p,p,p]
      exact models_slot R η (normalized_definitions G s t η hm) j
    · intro c hc
      apply (cmp _ _).mpr
      exact hm _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c,hc,rfl⟩)))

end Subtail.PaperGuards
