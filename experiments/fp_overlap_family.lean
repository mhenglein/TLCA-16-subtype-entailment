import Subtail.FPOverlapChain

/-! A constant depth suffices on an unbounded family of overlapping
responses. The result is about the comparison, independent of scan order. -/
namespace Subtail.FP.OverlapFamily
open Overlap
open scoped Subtail.FP.Overlap

variable {n : Nat} (f g : Fin (n+1) → Fin (n+1))

/-- If all cells up to width w pass, one further round handles width
2w+1. The direct bound at a singleton supplies each endpoint check. -/
theorem widen (d w : Nat) (point : ∀ x, f x ⊑ g x)
    (prev : ∀ l h : Fin (n+1), l ≤ h → h.val - l.val ≤ w →
      verify (chain n) f g d l h = true)
    (l h : Fin (n+1)) (ord : l ≤ h) (size : h.val - l.val ≤ 2*w+1) :
    verify (chain n) f g (d+1) l h = true := by
  by_cases lt : l.val < h.val
  · let m : Fin (n+1) := ⟨(l.val+h.val)/2,by omega⟩
    let r : Fin (n+1) := ⟨(l.val+h.val)/2+1,by omega⟩
    have splitEq : (chain n).split l h = some (m,r) := by
      simp only [chain,bisect,dif_pos lt,m,r]
    have hm : m.val = (l.val+h.val)/2 := rfl
    have hr : r.val = (l.val+h.val)/2+1 := rfl
    have left := prev l m (by omega) (by omega)
    have right := prev r h (by omega) (by omega)
    simp [verify,splitEq,left,right,point]
  · have eq : l = h := by omega
    subst h
    exact accepts_bound _ _ _ _ _ _ (point l)

/-- Four cells can suffice even when the domain is much larger. -/
theorem two_rounds (w : Nat) (size : n ≤ 4*w+3)
    (bound : ∀ l h : Fin (n+1), l ≤ h → h.val - l.val ≤ w → f h ⊑ g l) :
    verify (chain n) f g 2 0 (Fin.last n) = true := by
  have point := fun x => bound x x (Fin.le_refl _) (by simp)
  have base := fun l h a b => accepts_bound (chain n) f g 0 l h (bound l h a b)
  have half := widen f g 0 w point base
  exact widen f g 1 (2*w+1) point half _ _ (Fin.zero_le _) (by
    change n - 0 ≤ 2*(2*w+1)+1
    omega)

abbrev Input (n : Nat) := Fin (8*n+7+1)

def row (n offset : Nat) (x : Input n) : Input n :=
  ⟨min (8*n+7) (x.val/2 + offset),by omega⟩

theorem monotone (n offset : Nat) : Mono (row n offset) := by
  intro x y h
  change x.val ≤ y.val at h
  change min (8*n+7) (x.val/2 + offset) ≤ min (8*n+7) (y.val/2 + offset)
  omega

/-- Here s = n+1. Clipping is inactive for both offsets. The two rows
share the value 2s, the outer bound fails, and depth two succeeds. -/
theorem family (n r : Nat) (small : r < n) :
    (∃ x, row n r x = row n (2*(n+1)) 0) ∧
    ¬ row n r (Fin.last (8*n+7)) ⊑ row n (2*(n+1)) 0 ∧
    verify (chain (8*n+7)) (row n r) (row n (2*(n+1))) 2 0 (Fin.last (8*n+7)) = true := by
  constructor
  · refine ⟨⟨4*(n+1)-2*r,by omega⟩, Fin.ext ?_⟩
    simp only [row,Fin.val_zero]
    omega
  constructor
  · change ¬ (row n r _).val ≤ (row n (2*(n+1)) _).val
    simp only [row,Fin.val_last,Fin.val_zero]
    omega
  · apply two_rounds _ _ (2*n+1) (by omega)
    intro l h _ width
    change (row n r h).val ≤ (row n (2*(n+1)) l).val
    simp only [row]
    omega

#print axioms two_rounds
#print axioms family
end Subtail.FP.OverlapFamily
