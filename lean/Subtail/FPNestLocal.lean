import Subtail.FPNestBox
import Subtail.FPNestOrbit

/-! A finite local rule returning the maximal restricted responses for
one fixed first bit. Its input domain is indexed only by sampled rows. -/
namespace Subtail.FP.Nest
open Sparse RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D] [Code D]
variable (I : Instance k) (T : Test k D) (a : Bool) (S : List D)

abbrev Bag := Box (Table S)
abbrev LayerOn (k : Nat) := (Ix S → D) × (Fin k → Bag S) × (Fin k → Bag S) × Bag S

def inputs (z : Label → LayerOn S k) (j : Ix S) (_ : D) (l : Label) := (z l).1 j

def stopAt (c : Colour k) (z : Label → LayerOn S k) (q : Fin k) : Table S :=
  fun j =>
    let y := (lastT I T c a q (inputs S z j)).1 (S.get j)
    (y,y)

def prepend (c : Colour k) (z : Label → LayerOn S k) (q : Fin k)
    (b : Bool) (t : Table S) : Table S :=
  fun j =>
    let child := (fun _ : D => (t j).1, fun _ : D => (t j).2)
    ((nextT I T c a q b (inputs S z j) child).1 (S.get j), (t j).2)

def raw (c : Colour k) (z : Label → LayerOn S k) (q : Fin k) : List (Table S) :=
  if clear I c q then
    if c.isEnd then [stopAt I T a S c z q]
    else EnumF.all.flatMap fun b => EnumF.all.flatMap fun p =>
      if step I p b = some q then
        ((z (.K b)).2.1 p).items.map (prepend I T a S c z q b)
      else []
  else []

def emit (z : Label → LayerOn S k) (q : Fin k) : List (Table S) :=
  EnumF.all.flatMap fun p =>
    if step I p a = some q then ((z (.K a)).2.1 p).items else []

omit [EnumF D] in
theorem raw_end (c : Colour k) (z : Label → LayerOn S k) (q : Fin k) (t : Table S)
    (h : c.isEnd = true) :
    t ∈ raw I T a S c z q ↔ clear I c q = true ∧ t = stopAt I T a S c z q := by
  simp [raw,h]

omit [EnumF D] in
theorem raw_more (c : Colour k) (z : Label → LayerOn S k) (q : Fin k) (t : Table S)
    (h : c.isEnd = false) :
    t ∈ raw I T a S c z q ↔ clear I c q = true ∧
      ∃ b p, step I p b = some q ∧ ∃ u ∈ ((z (.K b)).2.1 p).items,
        prepend I T a S c z q b u = t := by
  simp [raw,h,EnumF.all,EnumF.mem]

omit [EnumF D] in
theorem emit_iff (z : Label → LayerOn S k) (q : Fin k) (t : Table S) :
    t ∈ emit I a S z q ↔ ∃ p, step I p a = some q ∧ t ∈ ((z (.K a)).2.1 p).items := by
  simp [emit,EnumF.all,EnumF.mem]

theorem prepend_le (c : Colour k) {z w : Label → LayerOn S k} (q : Fin k) (b : Bool)
    (hz : ∀ j x, inputs S z j x ⊑ inputs S w j x) {t u : Table S} (le : t ⊑ u) :
    prepend I T a S c z q b t ⊑ prepend I T a S c w q b u := by
  intro j
  let child := fun r : Table S => (fun _ : D => (r j).1, fun _ : D => (r j).2)
  have hs : child t ⊑ child u := ⟨fun _ => (le j).1,fun _ => (le j).2⟩
  exact ⟨(next_mono I T c a q b (hz j) hs).1 (S.get j),(le j).2⟩

def lift : Test k (LayerOn S k) where
  rule c z :=
    (fun j => old T a (S.get j) c (inputs S z j (S.get j)),
     fun q => box (raw I T a S c z q),
     fun q => box (emit I a S z q),
     (z .F).2.2.1 c.state)
  ok := fun _ => false
  up := fun {_ _} _ => Dom.refl _
  mono := by
    intro c z w h
    have hz : ∀ j x, inputs S z j x ⊑ inputs S w j x := fun j _ l => (h l).1 j
    refine ⟨fun j => old_mono T a (Dom.refl _) c (hz j _),?_,?_,(h .F).2.2.1 c.state⟩
    · intro q
      apply box_le.mpr
      intro t ht
      have hm := box_mem ht
      cases he : c.isEnd with
      | true =>
        obtain ⟨hc,rfl⟩ := (raw_end I T a S c z q t he).mp hm
        obtain ⟨v,hv,le⟩ := box_cover ((raw_end I T a S c w q _ he).mpr ⟨hc,rfl⟩)
        refine ⟨v,hv,Dom.trans ?_ le⟩
        intro j
        have hx := (last_mono I T c a q (hz j)).1 (S.get j)
        exact ⟨hx,hx⟩
      | false =>
        obtain ⟨hc,b,p,hp,u,hu,rfl⟩ := (raw_more I T a S c z q t he).mp hm
        obtain ⟨v,hv,le⟩ := box_le.mp ((h _).2.1 p) u hu
        obtain ⟨r,hr,hv'⟩ := box_cover ((raw_more I T a S c w q _ he).mpr ⟨hc,b,p,hp,v,hv,rfl⟩)
        exact ⟨r,hr,Dom.trans (prepend_le I T a S c q b hz le) hv'⟩
    · intro q
      apply box_le.mpr
      intro t ht
      obtain ⟨p,hp,hm⟩ := (emit_iff I a S z q t).mp (box_mem ht)
      obtain ⟨u,hu,le⟩ := box_le.mp ((h _).2.1 p) t hm
      obtain ⟨r,hr,le'⟩ := box_cover ((emit_iff I a S w q u).mpr ⟨p,hp,hu⟩)
      exact ⟨r,hr,Dom.trans le le'⟩

end Subtail.FP.Nest
