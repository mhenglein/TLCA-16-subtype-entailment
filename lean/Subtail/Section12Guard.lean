import Subtail.Section12Syntax
import Subtail.PaperGuards

/-! A flat instance of the restricted language in Niehren–Priesnitz,
Theorem 14. All names are words. The empty name belongs to the extra
variable, and a nonempty name is the literal spelling of a subterm. -/
namespace Subtail.Section12.Upper
open ExpressionNormalization PaperTrees PaperGuards
variable {n : Nat}

abbrev Name := {u : Tape // Sym.delim ∉ u}
def full : Name := ⟨[],by simp⟩
def key (d : Names n) (e : Expr n) : Name := ⟨term d e,term_clean d e⟩

theorem key_ne (d : Names n) (e : Expr n) : key d e ≠ full :=
  fun h => term_nonempty d e (congrArg Subtype.val h)

theorem key_inj (d : Names n) : Function.Injective (key d) :=
  fun _ _ h => term_distinct d (congrArg Subtype.val h)

inductive Atom where
  | le (a b : Name)
  | eqn (a b c : Name)

def holds (σ : Name → Tree) : Atom → Prop
  | .le a b => Below (σ a) (σ b)
  | .eqn a b c => σ a = product (σ b) (σ c)

def satisfies (σ : Name → Tree) (C : List Atom) := ∀ c ∈ C, holds σ c

@[simp] theorem sat_append (σ : Name → Tree) (C D : List Atom) :
    satisfies σ (C ++ D) ↔ satisfies σ C ∧ satisfies σ D := by
  simp only [satisfies,List.mem_append]
  grind

@[simp] theorem sat_cons (σ : Name → Tree) (c : Atom) (C : List Atom) :
    satisfies σ (c :: C) ↔ holds σ c ∧ satisfies σ C := by
  simp [satisfies]

@[simp] theorem sat_nil (σ : Name → Tree) : satisfies σ [] := by simp [satisfies]

theorem sat_flat {α} (σ : Name → Tree) (C : List α) (f : α → List Atom) :
    satisfies σ (C.flatMap f) ↔ ∀ a ∈ C, satisfies σ (f a) := by
  induction C <;> simp_all

def writeName (k : Name) := k.val ++ [Sym.delim]
def writeAtom : Atom → Tape
  | .le a b => [.le] ++ writeName a ++ writeName b
  | .eqn a b c => [.eqn] ++ writeName a ++ writeName b ++ writeName c

structure Flat where
  constraints : List Atom
  lhs : Name
  rhs : Name

def restricted : Problem where
  Data := Flat
  code x := x.constraints.flatMap writeAtom ++ [.ask] ++ writeName x.lhs ++ writeName x.rhs
  yes x := ∀ σ, satisfies σ x.constraints → Below (σ x.lhs) (σ x.rhs)

def defs (d : Names n) : Expr n → List Atom
  | .prod l r =>
    defs d l ++ defs d r ++
    [.le (key d (.prod l r)) full, .eqn (key d (.prod l r)) (key d l) (key d r)]
  | e => [.le (key d e) full]

def clause (d : Names n) (c : Expr n × Expr n) :=
  defs d c.1 ++ defs d c.2 ++ [.le (key d c.1) (key d c.2)]

def translate (u : Free) : Flat :=
  ⟨u.G.flatMap (clause u.names) ++ defs u.names u.s ++ defs u.names u.t ++
    [.eqn full full full], key u.names u.s, key u.names u.t⟩

/-- A source model fixes all keys simultaneously, even when two
occurrences are spelt identically. Only proofs need this assignment. -/
noncomputable def extend (d : Names n) (ρ : TreeSemantics.Valuation n) (w : Name) : Tree := by
  classical
  exact if h : ∃ e, key d e = w then
    Classical.choose (guarded_realization (ExpressionNormalization.eval ρ (Classical.choose h)))
  else omegaTree

theorem extend_full (d : Names n) (ρ : TreeSemantics.Valuation n) :
    extend d ρ full = omegaTree := by
  unfold extend
  rw [dif_neg (fun ⟨e,h⟩ => key_ne d e h)]

theorem extend_key (d : Names n) (ρ : TreeSemantics.Valuation n) (e : Expr n) :
    Guarded (extend d ρ (key d e)) ∧
    P (extend d ρ (key d e)) = ExpressionNormalization.eval ρ e := by
  have h : ∃ f, key d f = key d e := ⟨e,rfl⟩
  unfold extend
  rw [dif_pos h]
  have g := Classical.choose_spec (guarded_realization (ExpressionNormalization.eval ρ (Classical.choose h)))
  exact ⟨g.1, g.2.trans (congrArg (ExpressionNormalization.eval ρ) (key_inj d (Classical.choose_spec h)))⟩

theorem extend_defs (d : Names n) (ρ : TreeSemantics.Valuation n) (e : Expr n) :
    satisfies (extend d ρ) (defs d e) := by
  have guard (a : Expr n) :
      Below (extend d ρ (key d a)) (extend d ρ full) := by
    rw [extend_full,guard_iff]
    exact (extend_key d ρ a).1
  induction e with
  | var | bot => simp [defs,holds,guard]
  | prod l r il ir =>
    simp only [defs, sat_append, sat_cons, holds, sat_nil, and_true]
    refine ⟨⟨il,ir⟩,guard _,?_⟩
    rw [guarded_eq (extend_key d ρ _).1
      (guarded_product (extend_key d ρ _).1 (extend_key d ρ _).1), positive_product,
      (extend_key d ρ _).2, (extend_key d ρ _).2, (extend_key d ρ _).2]
    rfl

theorem extend_cmp (d : Names n) (ρ : TreeSemantics.Valuation n) (a b : Expr n) :
    Below (extend d ρ (key d a)) (extend d ρ (key d b)) ↔
    TreeSemantics.Below (ExpressionNormalization.eval ρ a) (ExpressionNormalization.eval ρ b) := by
  rw [guarded_below (extend_key d ρ a).1,(extend_key d ρ a).2,(extend_key d ρ b).2]

noncomputable def restrict (d : Names n) (σ : Name → Tree) : TreeSemantics.Valuation n :=
  fun i => P (σ (key d (.var i)))

/-- The bottom case is impossible in the source fragment. -/
theorem recover (d : Names n) (σ : Name → Tree) (hw : σ full = omegaTree)
    (e : Expr n) (clean : e.hasBot = false) (ok : satisfies σ (defs d e)) :
    Guarded (σ (key d e)) ∧ P (σ (key d e)) =
      ExpressionNormalization.eval (restrict d σ) e := by
  induction e with
  | bot => cases clean
  | var =>
    simp [defs,holds,hw,guard_iff] at ok
    exact ⟨ok,rfl⟩
  | prod l r il ir =>
    simp only [Expr.hasBot,Bool.or_eq_false_iff] at clean
    simp only [defs,sat_append,sat_cons,holds,hw,guard_iff,sat_nil,and_true] at ok
    refine ⟨ok.2.1,?_⟩
    rw [ok.2.2,positive_product,(il clean.1 ok.1.1).2,(ir clean.2 ok.1.2).2]
    rfl

/-- Semantic reduction for the exact flat syntax emitted below. -/
theorem correct (u : Free) : constantFree.yes u ↔ restricted.yes (translate u) := by
  change ExprEntails u.G u.s u.t ↔ ∀ σ, satisfies σ (translate u).constraints →
    Below (σ (key u.names u.s)) (σ (key u.names u.t))
  simp only [translate,sat_append,sat_cons,sat_nil,and_true,holds,omega_equation,sat_flat]
  constructor
  · intro h σ m
    have recov := recover u.names σ m.2
    have src : ExprModels u.G (restrict u.names σ) := by
      intro c hc
      have b := m.1.1.1 c hc
      simp only [clause,sat_append,sat_cons,sat_nil,and_true,holds] at b
      have mem (e : Expr u.n) (he : e ∈ [c.1,c.2]) : e ∈ forest u.G u.s u.t :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,he⟩))
      have l := recov _ (u.clean _ (mem _ (by simp : c.1 ∈ [c.1,c.2]))) b.1.1
      have r := recov _ (u.clean _ (mem _ (by simp : c.2 ∈ [c.1,c.2]))) b.1.2
      rw [← l.2,← r.2]
      exact (guarded_below l.1).mp b.2
    have l := recov u.s (u.clean _ (by simp [forest])) m.1.1.2
    have r := recov u.t (u.clean _ (by simp [forest])) m.1.2
    rw [guarded_below l.1,l.2,r.2]
    exact h _ src
  · intro h ρ hm
    apply (extend_cmp u.names ρ _ _).mp
    apply h (extend u.names ρ)
    refine ⟨⟨⟨?_,extend_defs _ _ _⟩,extend_defs _ _ _⟩,extend_full _ _⟩
    intro c hc
    simp only [clause,sat_append,sat_cons,sat_nil,and_true,holds]
    exact ⟨⟨extend_defs _ _ _,extend_defs _ _ _⟩, (extend_cmp _ _ _ _).mpr (hm c hc)⟩

end Subtail.Section12.Upper
