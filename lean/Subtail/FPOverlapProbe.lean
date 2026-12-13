import Subtail.FPLiveSelect

/-! A positive comparison certifies the same two responses on the whole
input interval. The interval cover need not be disjoint or exhaustive
outside its parent. -/
namespace Subtail.FP.Overlap

structure Scheme (D : Type) [Dom D] where
  top : D
  greatest : ∀ x, x ⊑ top
  depth : Nat
  split : D → D → Option (D × D)
  cover : ∀ l h m n, split l h = some (m,n) →
    ∀ x, l ⊑ x → x ⊑ h → x ⊑ m ∨ n ⊑ x

abbrev Plan (D : Type) [Dom D] := Option (Scheme D)

variable {D : Type} [Dom D] (s : Scheme D)

def fromCap (cap : Live.Cap D) : Plan D :=
  cap.map fun h => ⟨h.val,h.property,0,fun _ _ => none,by simp⟩

def boolPlan : Plan Bool :=
  some ⟨true,fun _ _ => rfl,1,fun _ _ => some (false,true),by
    intro l h m n e x _ _
    cases e
    cases x
    · exact Or.inl (Dom.refl _)
    · exact Or.inr (Dom.refl _)⟩

/-- The first disjunct is the old certificate on a smaller interval.
Fail early on a genuine counterexample at either end. -/
def verify (f g : D → D) : Nat → D → D → Bool
  | 0, l, h => decide (f h ⊑ g l)
  | d+1, l, h =>
    decide (f h ⊑ g l) || (decide (f l ⊑ g l) && decide (f h ⊑ g h) &&
      match s.split l h with
      | none => false
      | some (m,n) => verify f g d l m && verify f g d n h)

theorem sound {f g : D → D} (hf : Mono f) (hg : Mono g) (d : Nat) (l h : D)
    (ok : verify s f g d l h = true) (x : D) (lo : l ⊑ x) (hi : x ⊑ h) :
    f x ⊑ g x := by
  induction d generalizing l h with
  | zero => exact Dom.trans (hf hi) (Dom.trans (of_decide_eq_true ok) (hg lo))
  | succ d ih =>
    simp only [verify, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with bound | ⟨_,both⟩
    · exact Dom.trans (hf hi) (Dom.trans bound (hg lo))
    cases e : s.split l h with
    | none => simp [e] at both
    | some mn =>
      obtain ⟨m,n⟩ := mn
      simp only [e,Bool.and_eq_true] at both
      rcases s.cover l h m n e x lo hi with left | right
      · exact ih l m both.1 lo left
      · exact ih n h both.2 right hi

theorem accepts_bound (f g : D → D) (d : Nat) (l h : D) (e : f h ⊑ g l) :
    verify s f g d l h = true := by
  cases d <;> simp [verify,e]

/- Share a lazy tree across all stop pairs. Forcing a row solves the old
cut once. A child inherits the parent's outer row, so a chain split adds
at most two new rows. No tree is stored in the refinement graph. -/
variable {Q : Type} (row : D → Thunk (Q → D))

abbrev Compare (Q : Type) := Thunk (Q → Q → Bool)

def prepare : Nat → D → D → Thunk (Q → D) → Thunk (Q → D) → Compare Q
  | 0, _, _, low, high =>
    Thunk.mk fun _ q p => decide (high.get q ⊑ low.get p)
  | d+1, l, h, low, high =>
    Thunk.mk fun _ =>
      let children := Thunk.mk fun _ =>
        (s.split l h).map fun (m,n) =>
          (prepare d l m low (row m), prepare d n h (row n) high)
      fun q p =>
        let u := high.get q
        let v := low.get p
        decide (u ⊑ v) || (decide (low.get q ⊑ v) && decide (u ⊑ high.get p) &&
          match children.get with
          | none => false
          | some (left,right) => left.get q p && right.get q p)

private theorem force {A : Type} (f : Unit → A) : (Thunk.mk f).get = f () := rfl

theorem prepare_eq (d : Nat) (l h : D) (q p : Q) :
    (prepare s row d l h (row l) (row h)).get q p =
      verify s (fun x => (row x).get q) (fun x => (row x).get p) d l h := by
  induction d generalizing l h with
  | zero => rfl
  | succ d ih =>
    cases e : s.split l h with
    | none => simp only [prepare,force,e,Option.map,verify]
    | some mn =>
      obtain ⟨m,n⟩ := mn
      simp only [prepare,force,e,Option.map,verify,ih]

end Subtail.FP.Overlap
