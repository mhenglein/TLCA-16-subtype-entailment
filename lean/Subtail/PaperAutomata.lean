import Subtail.PaperModels

/-!
# The semantic reduction in Theorem 12.3

Every state accepts. Epsilon edges consume no letter. The finite translation
uses two extra variables and one depth-two product context. The complexity
of the encoding and the source hardness theorem are ordinary arguments.
-/
namespace Subtail.PaperAutomata
open TreeSemantics ExpressionNormalization

structure Edge (n : Nat) where
  src : Fin n
  dst : Fin n
  symbol : Option Bool

variable {n : Nat} (A : List (Edge n))

inductive Reads : Fin n → Word → Prop
  | stop (i) : Reads i []
  | silent {i j w} : ⟨i,j,none⟩ ∈ A → Reads j w → Reads i w
  | step {i j w a} : ⟨i,j,some a⟩ ∈ A → Reads j w → Reads i (a :: w)

/-- Decode all complete blocks before the first illegal leading bit. -/
def fault : Word → Option Word
  | [] | [false] => none
  | true :: _ => some []
  | false :: a :: w => (fault w).map (a :: ·)

theorem fault_append {w u : Word} (h : fault w = some u) (v : Word) :
    fault (w ++ v) = some u := by
  induction w using fault.induct generalizing u with
  | case1 | case2 => simp [fault] at h
  | case3 => simpa [fault] using h
  | case4 a w ih =>
    rw [fault,Option.map_eq_some_iff] at h
    obtain ⟨s,hs,rfl⟩ := h
    simp [fault,ih hs]

def K : Tree where
  nodes w := fault w = none
  closed u v h := by
    cases e : fault u with
    | none => exact e
    | some t =>
      change fault (u ++ v) = none at h
      rw [fault_append e] at h
      contradiction

def stateTree (i : Fin n) : Tree where
  nodes w := ∀ u, fault w = some u → ¬ Reads A i u
  closed _ v h u e := h u (fault_append e v)

def H (x y : Tree) := product (product x y) bottom

theorem reference {B : Tree} (h : Below (H B B) B) : Below K B := by
  intro w
  induction w using fault.induct with
  | case1 | case2 => exact fun _ => h _ trivial
  | case3 => intro hw; cases hw
  | case4 a w ih =>
    intro hw
    have e : fault w = none := by
      change (fault w).map (a :: ·) = none at hw
      simpa using hw
    cases a <;> exact h _ (ih e)

/- The input uses one premise for each edge, plus H(b,b) ≤ b. -/
def b (n : Nat) : Fin (n+2) := 0
def z (n : Nat) : Fin (n+2) := 1
def x (i : Fin n) : Fin (n+2) := i.succ.succ

def context (i j : Fin (n+2)) : Expr (n+2) :=
  .prod (.prod (.var i) (.var j)) .bot

def edge (e : Edge n) : Expr (n+2) × Expr (n+2) :=
  (.var (x e.src), match e.symbol with
    | none => .var (x e.dst)
    | some false => context (x e.dst) (z n)
    | some true => context (z n) (x e.dst))

def premises : Input (n+2) := (context (b n) (b n), .var (b n)) :: A.map edge

theorem size : (premises A).length = A.length + 1 := by simp [premises]

def depth : Expr n → Nat
  | .var _ | .bot => 0
  | .prod l r => 1 + max (depth l) (depth r)

theorem depth_two (c) (hc : c ∈ premises A) :
    depth c.1 ≤ 2 ∧ depth c.2 ≤ 2 := by
  rcases List.mem_cons.mp hc with rfl | hc
  · simp [context,depth]
  · obtain ⟨⟨i,j,o⟩,_,rfl⟩ := List.mem_map.mp hc
    match o with
    | none | some false | some true => simp [edge,context,depth]

theorem edge_holds {ρ : Valuation (n+2)} (hm : ExprModels (premises A) ρ)
    {e : Edge n} (he : e ∈ A) : Below (ρ (x e.src)) (eval ρ (edge e).2) :=
  hm (edge e) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,he,rfl⟩))

/-- An extra readable letter rules out the next illegal leading bit. -/
theorem excludes {ρ : Valuation (n+2)} (hm : ExprModels (premises A) ρ)
    {i t} (hr : Reads A i t) {w u} (hf : fault w = some u) (ht : t = u ++ [false]) :
    ¬ (ρ (x i)).nodes w := by
  induction hr generalizing u w with
  | stop => simp at ht
  | silent he _ ih => exact fun h => ih hf ht (edge_holds A hm he w h)
  | @step i j t a he _ ih =>
    intro h
    have g := edge_holds A hm he w h
    match w with
    | [] | [false] => cases hf
    | true :: v =>
      cases a <;> exact g
    | false :: c :: v =>
      rw [fault,Option.map_eq_some_iff] at hf
      obtain ⟨s,hs,rfl⟩ := hf
      simp only [List.cons_append,List.cons.injEq] at ht
      obtain ⟨rfl,rfl⟩ := ht
      apply ih hs rfl
      cases a <;> exact g

theorem universal (i : Fin n) (hu : ∀ w, Reads A i w) :
    ExprEntails (premises A) (.var (x i)) (.var (b n)) := by
  intro ρ hm w hw
  have hb : Below (H (ρ (b n)) (ρ (b n))) (ρ (b n)) := hm _ List.mem_cons_self
  apply reference hb w
  change fault w = none
  cases e : fault w with
  | none => rfl
  | some u => exact (excludes A hm (hu (u ++ [false])) e rfl hw).elim

def code : Word → Word
  | [] => []
  | a :: w => false :: a :: code w

theorem fault_code (w : Word) : fault (code w ++ [true]) = some w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [code,fault,ih]

def valuation : Valuation (n+2) :=
  Fin.cases K (Fin.cases ⟨fun _ => True, fun _ _ h => h⟩ (stateTree A))

theorem models : ExprModels (premises A) (valuation A) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · change Below (H K K) K
    intro w hw
    match w with
    | [] | [false] => rfl
    | true :: v => exact hw.elim
    | false :: a :: v =>
      have hv : fault v = none := by cases a <;> exact hw
      change fault (false :: a :: v) = none
      simp [fault,hv]
  · obtain ⟨⟨i,j,o⟩,he,rfl⟩ := List.mem_map.mp hc
    intro w hw
    change (stateTree A i).nodes w at hw
    cases o with
    | none =>
      exact fun u h hr => hw u h (.silent he hr)
    | some a =>
      match w with
      | [] | [false] => cases a <;> trivial
      | true :: v => exact (hw [] rfl (.stop i)).elim
      | false :: c :: v =>
        by_cases e : c = a
        · subst c
          have hj : (stateTree A j).nodes v :=
            fun u h hr => hw (a :: u) (by simp [fault,h]) (.step he hr)
          cases a <;> exact hj
        · cases c <;> cases a <;> first | contradiction | trivial

/-- Even a universal input has a regular model of the premises. Ask a
uniformly false query to extract one from the arbitrary model. -/
theorem regular_model :
    ∃ ρ, ExprModels (premises A) ρ ∧ ∀ j, PaperModels.RegularTree (ρ j) := by
  have h : ¬ ExprEntails (premises A) (.prod .bot .bot) .bot :=
    fun e => e _ (models A) [] trivial
  obtain ⟨m,_,hm,_,_,hr⟩ := PaperModels.regular_countermodel _ _ _ h
  exact ⟨m.valuation,hm,hr⟩

theorem reduction (i : Fin n) :
    (∀ w, Reads A i w) ↔ ExprEntails (premises A) (.var (x i)) (.var (b n)) := by
  refine ⟨universal A i, fun h w => Classical.byContradiction fun hn => ?_⟩
  have hmem : (stateTree A i).nodes (code w ++ [true]) := by
    intro u hu
    rw [fault_code, Option.some.injEq] at hu
    exact hu ▸ hn
  have hK : fault (code w ++ [true]) = none :=
    h (valuation A) (models A) _ hmem
  rw [fault_code] at hK
  contradiction

theorem regular_reduction (i : Fin n) :
    (∀ w, Reads A i w) ↔
      PaperModels.RegularExprEntails (premises A) (.var (x i)) (.var (b n)) :=
  (reduction A i).trans (PaperModels.entails_iff_regular_entails _ _ _)

end Subtail.PaperAutomata
