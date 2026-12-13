import Subtail.FPPosetEval

/-! When does a fixed probe list suffice against every monotone competitor?
The necessity direction alone uses a greatest output. -/
namespace Subtail.FP.Equal
variable {A D : Type} [Dom A] [Dom D]

/-- The observed values below x have f x as their least upper bound
when f is monotone. Only the leastness implication is needed here. -/
def Generates (s : List A) (f : A → D) : Prop :=
  ∀ x z, (∀ y ∈ s, y ⊑ x → f y ⊑ z) → f x ⊑ z

theorem on_probes {s : List A} {f g : A → D} (covers : Generates s f) (hg : Mono g) :
    (∀ y ∈ s, f y ⊑ g y) ↔ ∀ x, f x ⊑ g x :=
  ⟨fun h x => covers x (g x) fun y hy le => Dom.trans (h y hy) (hg le),
   fun h y _ => h y⟩

theorem generates_iff (s : List A) (f : A → D) (top : D) (greatest : ∀ d : D, d ⊑ top) :
    Generates s f ↔ ∀ g : A → D, Mono g → (∀ y ∈ s, f y ⊑ g y) → ∀ x, f x ⊑ g x := by
  refine ⟨fun h _ hg => (on_probes h hg).mp, ?_⟩
  intro exactOn x z h
  let g := fun y => if y ⊑ x then z else top
  have mono : Mono g := by
    intro u v uv
    by_cases below : v ⊑ x
    · simp only [g,if_pos below,if_pos (Dom.trans uv below),Dom.refl]
    · rw [show g v = top from if_neg below]
      exact greatest _
  have pass : ∀ y ∈ s, f y ⊑ g y := by
    intro y hy
    unfold g
    split
    · exact h y hy ‹_›
    · exact greatest _
  simpa only [g,if_pos (Dom.refl x)] using exactOn g mono pass x

open RankQuery RankQueryFinishTrace Live
variable {k : Nat} [EnumF D] (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool)

/-- Preparing once per bit allows every pair to share the same delayed cuts. -/
structure Prepared where
  quick : Fin k → Fin k → Bool
  scan : Fin k → Fin k → Bool
  spec : ∀ q p, (quick q p || scan q p) = true ↔ stop I T B a q ⊑ stop I T B a p

def Prepared.le {I : Instance k} {T : Test k D} {B : Reference k} {a : Bool}
    (t : Prepared I T B a) (q p : Fin k) := t.quick q p || t.scan q p

abbrev Method := ∀ (B : Reference k) (a : Bool), Prepared I T B a

def probes (rows : List (Poset.Row I T B a)) (q p : Fin k) :=
  rows.all fun y => decide (Poset.read I T B a q y ⊑ Poset.read I T B a p y)

theorem probes_iff (rows : List (Poset.Row I T B a)) (q p : Fin k)
    (h : Generates (rows.map (fun r => r.val.1)) (stop I T B a q).1) :
    probes I T B a rows q p = true ↔ stop I T B a q ⊑ stop I T B a p := by
  have suffice := on_probes h (increasing I T B a p)
  simp only [List.forall_mem_map] at suffice
  simp only [probes,List.all_eq_true,decide_eq_true_eq,Poset.read_eq]
  rw [suffice]
  exact ⟨fun le => ⟨le,le⟩, fun le => le.1⟩

/-- An endpoint factors through its colour key. In particular a constant
key is allowed when every endpoint uses the same expression. -/
structure EndRule where
  key : Colour k → Nat
  eval : Nat → (Label → D) → D
  atEnd : ∀ c, c.isEnd = true → ∀ z, T.rule c z = eval (key c) z

open RankQueryCompiler

def tag (e : EndRule T) (q : Fin k) :=
  e.key (freshMap I q none (oldColour I B (endpoint B)))

theorem same_rule (e : EndRule T) {q p : Fin k} (h : tag I T B e q = tag I T B e p) :
    stop I T B a q = stop I T B a p := by
  have same : (stop I T B a q).1 = (stop I T B a p).1 := by
    funext x
    simp only [stop,pair,lastT]
    rw [e.atEnd _ rfl, e.atEnd _ rfl]
    exact congrArg (fun key => e.eval key _) h
  exact Prod.ext same same

/-- Defer the *entire* fallback, including the interval guide, until
a comparison has unequal keys. -/
def keyed (e : EndRule T) (plan : Overlap.Plan D) : Method I T := fun B a =>
  -- Caching this pair shares the guide even for the reverse comparison.
  let slow := Thunk.mk fun _ => (Poset.guide I T B a plan, Poset.index I T B a)
  { quick := fun q p => decide (tag I T B e q = tag I T B e p)
    scan := fun q p => Poset.compareAt I T B a slow.get.1 slow.get.2 q p
    spec := by
      intro q p
      change (_ || Poset.compareAt I T B a (Poset.guide I T B a plan)
        (Poset.index I T B a) q p) = true ↔ _
      rw [Bool.or_eq_true,decide_eq_true_eq,Poset.compare_iff]
      exact ⟨fun t => t.elim (fun he => sub_of_eq (same_rule I T B a e he)) id, Or.inr⟩ }

end Subtail.FP.Equal
