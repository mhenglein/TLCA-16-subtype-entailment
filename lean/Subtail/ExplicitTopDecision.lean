import Subtail.EntailmentFast
import Subtail.ExplicitTopDualProjection

/-!
# TLCA 16: bottom, top and a covariant binary product

A tree has two prefix-closed observations at every address. The positive
one means "not bottom", the negative one "not top". At least one holds.
Both hold at a product. Below a leaf its label persists by prefix closure.
See the representation proof in Lemma 14.1 of the paper.
-/
namespace Subtail.ExplicitTopDecision

open TreeSemantics
open ExplicitTopDualProjection (System Model Languages PositiveEntails PositiveSatisfiable)

inductive Expr (n : Nat) where
  | var (x : Fin n)
  | bot
  | top
  | prod (l r : Expr n)

abbrev Input (n : Nat) := List (Expr n × Expr n)

variable {n : Nat}

def full : Tree := ⟨fun _ => True, fun _ _ h => h⟩

/-- The two directions share the same product clause. -/
def observe (neg : Bool) (ρ : Valuation n) : Expr n → Tree
  | .var x => ρ x
  | .bot => if neg then full else bottom
  | .top => if neg then bottom else full
  | .prod l r => product (observe neg ρ l) (observe neg ρ r)

def Le (P Q : Valuation n) (s t : Expr n) : Prop :=
  Below (observe false P s) (observe false P t) ∧
  Below (observe true Q t) (observe true Q s)

/-- One pair per variable. The same valuation interprets every occurrence. -/
def Entails (G : Input n) (s t : Expr n) : Prop :=
  ∀ P Q : Valuation n, (∀ x w, (P x).nodes w ∨ (Q x).nodes w) →
    (∀ c ∈ G, Le P Q c.1 c.2) → Le P Q s t

theorem cover_expr (P Q : Valuation n) (h : ∀ x w, (P x).nodes w ∨ (Q x).nodes w)
    (e : Expr n) (w : Word) :
    (observe false P e).nodes w ∨ (observe true Q e).nodes w := by
  induction e generalizing w with
  | var x => exact h x w
  | bot => exact .inr trivial
  | top => exact .inl trivial
  | prod l r hl hr =>
    match w with
    | [] => exact .inl trivial
    | false :: v => exact hl v
    | true :: v => exact hr v

/- Use the expressions themselves as names in the lifting lemma. This system
is only a proof device. The executable translation traverses finite syntax. -/
def system (G : Input n) (neg : Bool) : System (Expr n) where
  leq x y := (if neg then (y,x) else (x,y)) ∈ G
  bot x := x = (if neg then .top else .bot)
  top x := x = (if neg then .bot else .top)
  prod x l r := x = .prod l r

def family (neg : Bool) (ρ : Valuation n) : Languages (Expr n) :=
  fun e => (observe neg ρ e).nodes

theorem family_model (G : Input n) (neg : Bool) (ρ : Valuation n)
    (h : ∀ {x y}, (system G neg).leq x y → Below (observe neg ρ x) (observe neg ρ y)) :
    Model (system G neg) (family neg ρ) := by
  refine ⟨fun e => (observe neg ρ e).closed, h, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x rfl
    cases neg <;> exact fun _ h => h
  · rintro x rfl
    cases neg <;> exact fun _ => trivial
  · rintro x l r rfl
    trivial
  · rintro x l r rfl w
    exact Iff.rfl
  · rintro x l r rfl w
    exact Iff.rfl

/-- A model on all expressions is determined by its restriction to variables. -/
theorem restrict_family {G : Input n} {neg : Bool} {A : Languages (Expr n)}
    (M : Model (system G neg) A) :
    ∃ ρ : Valuation n, A = family neg ρ := by
  refine ⟨fun x => ⟨A (.var x), M.closed _⟩, ?_⟩
  funext e w
  apply propext
  unfold family
  induction e generalizing w with
  | var x => exact Iff.rfl
  | bot =>
    cases neg
    · exact iff_false_intro (M.bot (x := .bot) rfl w)
    · exact iff_true_intro (M.top (x := .bot) rfl w)
  | top =>
    cases neg
    · exact iff_true_intro (M.top (x := .top) rfl w)
    · exact iff_false_intro (M.bot (x := .top) rfl w)
  | prod l r hl hr =>
    have hp : (system G neg).prod (.prod l r) l r := rfl
    match w with
    | [] => exact iff_true_intro (M.prodRoot hp)
    | false :: v => exact (M.prodLeft hp v).trans (hl v)
    | true :: v => exact (M.prodRight hp v).trans (hr v)

theorem paired_iff (G : Input n) (s t : Expr n) :
    Entails G s t ↔ ExplicitTopDualProjection.Entails (system G false) s t := by
  constructor
  · intro h A B m
    obtain ⟨P, rfl⟩ := restrict_family m.1
    obtain ⟨Q, rfl⟩ := restrict_family (G := G) (neg := true) m.2.1
    exact h P Q (fun x => m.2.2 (.var x))
      (fun c hc => ⟨m.1.leq hc, m.2.1.leq hc⟩)
  · intro h P Q cover hm
    exact h _ _ ⟨family_model G false P (fun {x y} h => (hm (x,y) h).1),
      family_model G true Q (fun {x y} h => (hm (y,x) h).2), cover_expr P Q cover⟩

/- Slot zero denotes the full language. The lower bound alone forces
every word by induction. The converse lets the solver reuse the equation
without unfolding a cycle. Original variables move to successor slots. -/
def project (neg : Bool) : Expr n → ExpressionNormalization.Expr (n+1)
  | .var x => .var x.succ
  | .bot => if neg then .var 0 else .bot
  | .top => if neg then .bot else .var 0
  | .prod l r => .prod (project neg l) (project neg r)

def compile (G : Input n) (neg : Bool) : ExpressionNormalization.Input (n+1) :=
  let ω : ExpressionNormalization.Expr (n+1) := .var 0
  (.prod ω ω, ω) :: (ω, .prod ω ω) :: G.map fun (s,t) =>
    if neg then (project neg t, project neg s) else (project neg s, project neg t)

open ExpressionNormalization (eval ExprModels)

theorem full_of_lower (T : Tree) (h : Below (product T T) T) : T = full := by
  suffices all : ∀ w, T.nodes w from
    ExpressionNormalization.tree_eq_of_below (fun _ _ => trivial) (fun w _ => all w)
  intro w
  induction w with
  | nil => exact h [] trivial
  | cons a w ih => cases a <;> exact h _ ih

theorem eval_project (neg : Bool) (ρ : Valuation (n+1)) (h : ρ 0 = full)
    (e : Expr n) :
    eval ρ (project neg e) = observe neg (fun x => ρ x.succ) e := by
  induction e with
  | var => rfl
  | bot | top => cases neg <;> simp [project, eval, observe, h]
  | prod l r hl hr => simp only [project, eval, observe, hl, hr]

theorem compile_iff (G : Input n) (neg : Bool) (ρ : Valuation (n+1)) :
    ExprModels (compile G neg) ρ ↔
      ρ 0 = full ∧ Model (system G neg) (family neg (fun x => ρ x.succ)) := by
  constructor
  · intro hm
    have h := full_of_lower (ρ 0) (hm _ List.mem_cons_self)
    refine ⟨h, family_model G neg _ ?_⟩
    intro x y hxy
    rw [← eval_project neg ρ h, ← eval_project neg ρ h]
    apply hm (project neg x, project neg y)
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨_, hxy, by cases neg <;> rfl⟩
  · rintro ⟨h, M⟩ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · change Below (product (ρ 0) (ρ 0)) (ρ 0)
      rw [h]
      exact fun _ _ => trivial
    rcases List.mem_cons.mp hc with rfl | hc
    · change Below (ρ 0) (product (ρ 0) (ρ 0))
      rw [h]
      intro w _
      match w with
      | [] | false :: _ | true :: _ => trivial
    obtain ⟨⟨s,t⟩, hst, rfl⟩ := List.mem_map.mp hc
    cases neg <;> simp only [Bool.false_eq_true, if_false, if_true, eval_project _ ρ h]
    · exact M.leq (x := s) (y := t) hst
    · exact M.leq (x := t) (y := s) hst

def check (G : Input n) (neg : Bool) (s t : Expr n) : Bool :=
  EntailmentFast.entailsCheck (compile G neg) (project neg s) (project neg t)

theorem check_correct (G : Input n) (neg : Bool) (s t : Expr n) :
    check G neg s t = true ↔ PositiveEntails (system G neg) s t := by
  rw [check, EntailmentFast.entailsCheck_correct]
  constructor
  · intro he A M
    obtain ⟨ρ, rfl⟩ := restrict_family M
    let η : Valuation (n+1) := Fin.cases full ρ
    have h : η 0 = full := rfl
    have hm := he η ((compile_iff G neg η).mpr ⟨h, by simpa [η] using M⟩)
    rw [eval_project neg η h, eval_project neg η h] at hm
    simpa [η, family, Below, ExplicitTopDualProjection.Included] using hm
  · intro he ρ hm
    obtain ⟨h, M⟩ := (compile_iff G neg ρ).mp hm
    rw [eval_project neg ρ h, eval_project neg ρ h]
    exact he _ M

/-- The root of a product can never be below bottom. In the negative
projection the empty language is the translation of top. -/
def unsat (G : Input n) (neg : Bool) : Bool :=
  let z : Expr n := if neg then .top else .bot
  check G neg (.prod z z) z

theorem unsat_correct (G : Input n) (neg : Bool) :
    unsat G neg = true ↔ ¬ PositiveSatisfiable (system G neg) := by
  rw [unsat, check_correct]
  constructor
  · rintro he ⟨A, M⟩
    let z : Expr n := if neg then .top else .bot
    exact M.bot (x := z) rfl [] (he A M [] (M.prodRoot (x := .prod z z) (l := z) (r := z) rfl))
  · exact fun h A M => False.elim (h ⟨A,M⟩)

def entailsCheck (G : Input n) (s t : Expr n) : Bool :=
  unsat G false || unsat G true || (check G false s t && check G true t s)

theorem entailsCheck_correct (G : Input n) (s t : Expr n) :
    entailsCheck G s t = true ↔ Entails G s t := by
  rw [paired_iff, ExplicitTopDualProjection.entails_iff_projections]
  simp only [entailsCheck, Bool.or_eq_true, Bool.and_eq_true, unsat_correct,
    check_correct, or_assoc]
  rfl

end Subtail.ExplicitTopDecision
