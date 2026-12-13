import Subtail.FPTest
import Subtail.FPTrace

/-! A finite positive scanner. One transition chooses one suffix for the
entire pair of tables, including all possible inputs at the first vertex. -/
namespace Subtail.FP
open RankQuery RankQueryCompiler RankQueryFinishTrace

abbrev PairT (D : Type) := (D → D) × (D → D)
abbrev Layer (k : Nat) (D : Type) :=
  (Bool → D → D) × (Bool → Fin k → PairT D → Bool) ×
  (Bool → Fin k → Bool) × Bool

variable {k : Nat} {D : Type} [Dom D] [EnumF D]

def someF {A : Type} [EnumF A] (p : A → Bool) : Bool :=
  EnumF.all.any p

@[simp] theorem someF_iff {A : Type} [EnumF A] {p : A → Bool} :
    someF p = true ↔ ∃ a, p a = true := by
  simp only [someF, List.any_eq_true, EnumF.all, EnumF.mem, true_and]

def atOld (z : Label → Layer k D) (a : Bool) (x : D) : Label → D :=
  fun l => (z l).1 a x

variable (I : Instance k) (T : Test k D)

/-- The last row keeps the wrap even when the strip has length one. -/
def lastRow (a : Bool) (x h : D) (r : Label → D) : Label → D
  | .F => h
  | .S => Dom.bot
  | .K b => if b = a then x else r (.K b)

def nextRow (b : Bool) (y h : D) (r : Label → D) : Label → D
  | .F => h
  | .S => y
  | .K d => if d = b then y else r (.K d)

def lastT (c : Colour k) (a : Bool) (q : Fin k) (u : D → Label → D) : PairT D :=
  let f := fun x => T.rule (freshMap I q none c)
    (lastRow a x (old T a x c (u x)) (u x))
  (f, f)

def nextT (c : Colour k) (a : Bool) (q : Fin k) (b : Bool)
    (u : D → Label → D) (s : PairT D) : PairT D :=
  (fun x => T.rule (freshMap I q (some b) c)
    (nextRow b (s.1 x) (old T a x c (u x)) (u x)), s.2)

theorem last_mono (c : Colour k) (a : Bool) (q : Fin k)
    {u v : D → Label → D} (h : ∀ x, u x ⊑ v x) :
    lastT I T c a q u ⊑ lastT I T c a q v := by
  suffices hh : ∀ x, lastRow a x (old T a x c (u x)) (u x) ⊑
      lastRow a x (old T a x c (v x)) (v x) from
    ⟨fun x => T.mono _ (hh x), fun x => T.mono _ (hh x)⟩
  intro x l
  cases l with
  | F => exact old_mono _ _ (Dom.refl _) _ (h x)
  | S => exact Dom.refl _
  | K b => simp only [lastRow]; split <;> first | exact Dom.refl _ | exact h x _

theorem next_mono (c : Colour k) (a : Bool) (q : Fin k) (b : Bool)
    {u v : D → Label → D} (h : ∀ x, u x ⊑ v x)
    {s t : PairT D} (hs : s ⊑ t) :
    nextT I T c a q b u s ⊑ nextT I T c a q b v t := by
  refine ⟨fun x => T.mono _ ?_, hs.2⟩
  intro l
  cases l with
  | F => exact old_mono _ _ (Dom.refl _) _ (h x)
  | S => exact hs.1 x
  | K d => simp only [nextRow]; split <;> first | exact hs.1 x | exact h x _

def scan (c : Colour k) (z : Label → Layer k D) (a : Bool) (q : Fin k)
    (s : PairT D) : Bool :=
  clear I c q && if c.isEnd then decide (s ⊑ lastT I T c a q (atOld z a))
  else someF fun b => someF fun p => (step I p b == some q) &&
    someF fun t => decide (s ⊑ nextT I T c a q b (atOld z a) t) &&
      (z (.K b)).2.1 a p t

def wins (s : PairT D) := T.ok (s.2 (mu s.1))

def start (z : Label → Layer k D) (a : Bool) (q : Fin k) : Bool :=
  someF fun p => (step I p a == some q) &&
    someF fun s => (z (.K a)).2.1 a p s && wins T s

def liftRule (c : Colour k) (z : Label → Layer k D) : Layer k D :=
  (fun a x => old T a x c (atOld z a x), scan I T c z,
    start I T z, someF fun a => (z .F).2.2.1 a c.state)

theorem scan_mono (c : Colour k) {z w : Label → Layer k D} (h : z ⊑ w)
    (a : Bool) (q : Fin k) (s : PairT D) :
    scan I T c z a q s = true → scan I T c w a q s = true := by
  have ho : ∀ x, atOld z a x ⊑ atOld w a x := fun x l => (h l).1 a x
  unfold scan
  cases he : c.isEnd <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, someF_iff, decide_eq_true_eq]
  · rintro ⟨hc,b,p,hd,t,hs,ht⟩
    exact ⟨hc,b,p,hd,t,Dom.trans hs (next_mono _ _ _ _ _ _ ho (Dom.refl _)),
      (h _).2.1 a p t ht⟩
  · exact fun ⟨hc,hs⟩ => ⟨hc,Dom.trans hs (last_mono _ _ _ _ _ ho)⟩

def pre : Test k (Layer k D) where
  rule := liftRule I T
  ok := fun z => z.2.2.2
  up := fun {_ _} h => h.2.2.2
  mono := by
    intro c z w h
    refine ⟨fun a x => old_mono T a (Dom.refl _) c (fun l => (h l).1 a x),
      scan_mono I T c h, ?_, ?_⟩
    · intro a q
      change start I T z a q = true → start I T w a q = true
      simp only [start, someF_iff, Bool.and_eq_true]
      rintro ⟨p,hs,s,hz,hw⟩
      exact ⟨p,hs,s,(h _).2.1 a p s hz,hw⟩
    · change (someF fun a => (z .F).2.2.1 a c.state) = true →
        (someF fun a => (w .F).2.2.1 a c.state) = true
      simp only [someF_iff]
      exact fun ⟨a,ha⟩ => ⟨a,(h _).2.2.1 a c.state ha⟩

end Subtail.FP
