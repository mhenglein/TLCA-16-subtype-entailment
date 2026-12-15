import Subtail.Section12Hardness

/-! An answer is a property of the literal input word. The finite ambient
carrier and the names of unused variables cannot supply hidden advice. -/
namespace Subtail.Section12
open ExpressionNormalization TreeSemantics

def positives (P : Problem) (w : Tape) : Prop := ∃ a, P.code a = w ∧ P.yes a

/-- A semantic readback, not a decision procedure. -/
structure Reading where
  bits : List Bool
  values : List Tree
  models : Prop
  answer : Prop

def read (ρ : List Bool → Tree) (r : Reading) (a : Sym) : Reading :=
  match a, r.values with
  | .start, _ => {r with bits := []}
  | .bit b, _ => {r with bits := r.bits ++ [b]}
  | .stop, _ => ⟨[],ρ r.bits :: r.values,r.models,r.answer⟩
  | .bot, _ => {r with values := bottom :: r.values}
  | .prod, y :: x :: z => {r with values := product x y :: z}
  | .le, y :: x :: z => {r with values := z, models := r.models ∧ Below x y}
  | .ask, y :: x :: z => {r with values := z, answer := r.models → Below x y}
  | _, _ => r

def meaning (w : Tape) :=
  ∀ ρ, (w.foldl (read ρ) ⟨[],[],True,True⟩).answer

variable {n : Nat}

theorem read_bits (ρ : List Bool → Tree) (a b : List Bool) (s p q) :
    (b.map Sym.bit).foldl (read ρ) ⟨a,s,p,q⟩ = ⟨a ++ b,s,p,q⟩ := by
  induction b generalizing a with
  | nil => simp
  | cons c b ih =>
    change (b.map Sym.bit).foldl (read ρ) ⟨a ++ [c],s,p,q⟩ = _
    rw [ih]
    simp

theorem read_term (ρ : List Bool → Tree) (d : Names n) (e : Expr n) (s p q) :
    (term d e).foldl (read ρ) ⟨[],s,p,q⟩ =
      ⟨[],eval (ρ ∘ d.digits) e :: s,p,q⟩ := by
  induction e generalizing s with
  | bot => rfl
  | var i =>
    simp only [term,ident,List.foldl_append]
    change read ρ (((d.digits i).map Sym.bit).foldl (read ρ) ⟨[],s,p,q⟩) .stop = _
    rw [read_bits,List.nil_append]
    rfl
  | prod l r il ir =>
    rw [term,List.foldl_append,List.foldl_append,il,ir]
    rfl

theorem read_list (ρ : List Bool → Tree) (d : Names n) (G : Input n) (p : Prop) :
    (G.flatMap (pair d .le)).foldl (read ρ) ⟨[],[],p,True⟩ =
      ⟨[],[],p ∧ ExprModels G (ρ ∘ d.digits),True⟩ := by
  induction G generalizing p with
  | nil => simp [ExprModels]
  | cons c G ih =>
    rw [List.flatMap_cons,List.foldl_append]
    unfold pair
    rw [List.foldl_append,List.foldl_append,read_term,read_term]
    change (G.flatMap (pair d .le)).foldl (read ρ)
      ⟨[],[],p ∧ Below (eval (ρ ∘ d.digits) c.1) (eval (ρ ∘ d.digits) c.2),True⟩ = _
    rw [ih]
    simp [ExprModels,and_assoc]

theorem meaning_formula (d : Names n) (G : Input n) (s t : Expr n) :
    meaning (formula d G s t) ↔ ExprEntails G s t := by
  have atNames (ρ : List Bool → Tree) :
      ((formula d G s t).foldl (read ρ) ⟨[],[],True,True⟩).answer ↔
      (ExprModels G (ρ ∘ d.digits) → Below (eval (ρ ∘ d.digits) s) (eval (ρ ∘ d.digits) t)) := by
    rw [formula, List.foldl_append, read_list]
    simp only [pair,List.foldl_append,read_term,true_and]
    rfl
  constructor
  · intro h ρ hm
    classical
    let η := fun w => if u : ∃ i, d.digits i = w then ρ (Classical.choose u) else bottom
    have e : η ∘ d.digits = ρ := by
      funext i
      have a : ∃ j, d.digits j = d.digits i := ⟨i,rfl⟩
      simp only [Function.comp_apply,η,dif_pos a]
      exact congrArg ρ (d.distinct (Classical.choose_spec a))
    have v := (atNames η).mp (h η)
    rw [e] at v
    exact v hm
  · intro h ρ
    exact (atNames ρ).mpr (h _)

theorem free_meaning (u : Free) : meaning (constantFree.code u) ↔ constantFree.yes u :=
  meaning_formula u.names u.G u.s u.t

namespace Lower
theorem target_meaning (r : Bool) (a : Shallow) :
    meaning ((target r).code a) ↔ (target r).yes a := by
  have h := meaning_formula a.names a.G (.var a.lhs) (.var a.rhs)
  cases r
  · exact h
  · exact h.trans (PaperModels.entails_iff_regular_entails _ _ _)

theorem source_meaning (a : NFA) :
    meaning (filter.feed filter.start (input a)).2 ↔ closedUniv.yes a := by
  rw [feed_input a false, target_meaning]
  exact (correct a false).symm

/-- It suffices to agree on the guaranteed outputs, for negative as
well as positive instances. The machine never tests the promise. -/
theorem hard_on_image (hHR : Hard closedUniv) (r : Bool) (L : Tape → Prop)
    (agree : ∀ a, L ((target r).code a) ↔ (target r).yes a) : Hard (language L) := by
  intro S hS
  have h := hardness hHR
  have hr : Hard (target r) := by cases r; exact h.1; exact h.2
  obtain ⟨m,c,p,hp,g⟩ := hr S hS
  refine ⟨m,c,p,hp,fun x => ?_⟩
  obtain ⟨a,u,le,v⟩ := g x
  exact ⟨(target r).code a,u,le,v.trans (agree a).symm⟩

/-- Positive words subject to the depth and satisfiability restrictions. -/
theorem language_hard (hHR : Hard closedUniv) (r : Bool) :
    Hard (language (positives (target r))) := by
  apply hard_on_image hHR r
  intro a
  refine ⟨?_,fun ha => ⟨a,rfl,ha⟩⟩
  rintro ⟨b,e,hb⟩
  apply (target_meaning r a).mp
  rw [← e]
  exact (target_meaning r b).mpr hb

/-- All finite bottom/product expressions, without any input promise. -/
def entailment (regular : Bool) (w : Tape) : Prop :=
  ∃ (n : Nat) (d : Names n) (G : Input n) (s t : Expr n), formula d G s t = w ∧
    (if regular then PaperModels.RegularExprEntails G s t else ExprEntails G s t)

theorem general_hard (hHR : Hard closedUniv) (r : Bool) :
    Hard (language (entailment r)) := by
  apply hard_on_image hHR r
  intro a
  refine ⟨?_,fun ha => ⟨a.n,a.names,a.G,.var a.lhs,.var a.rhs,rfl,ha⟩⟩
  rintro ⟨n,d,G,s,t,e,h⟩
  apply (target_meaning r a).mp
  rw [← e,meaning_formula]
  cases r
  · exact h
  · exact (PaperModels.entails_iff_regular_entails _ _ _).mpr h

end Lower
end Subtail.Section12
