import Subtail.FPOverlapSelect

/-! Bisection is a complete comparison on a nonempty finite chain. -/
namespace Subtail.FP.Overlap

scoped instance (n : Nat) : Dom (Fin (n+1)) where
  le := (· ≤ ·)
  dec := fun a b => inferInstanceAs (Decidable (a ≤ b))
  refl := Fin.le_refl
  trans := Fin.le_trans
  anti := Fin.le_antisymm
  bot := 0
  low := Fin.zero_le

variable {n : Nat}

def bisect (l h : Fin (n+1)) : Option (Fin (n+1) × Fin (n+1)) :=
  if _lt : l.val < h.val then some (⟨(l.val+h.val)/2,by omega⟩,
    ⟨(l.val+h.val)/2+1,by omega⟩) else none

def chain (n : Nat) : Scheme (Fin (n+1)) where
  top := Fin.last n
  greatest := Fin.le_last
  depth := if n = 0 then 0 else n.log2 + 1
  split := bisect
  cover := by
    intro l h a b e x _ _
    unfold bisect at e
    split at e
    · cases e
      change x.val ≤ (l.val+h.val)/2 ∨ (l.val+h.val)/2 + 1 ≤ x.val
      omega
    · contradiction

def chainPlan (n : Nat) : Plan (Fin (n+1)) := some (chain n)

theorem complete (f g : Fin (n+1) → Fin (n+1)) (d : Nat) (l h : Fin (n+1))
    (ord : l ≤ h) (width : h.val - l.val < 2 ^ d)
    (le : ∀ x, l ≤ x → x ≤ h → f x ⊑ g x) :
    verify (chain n) f g d l h = true := by
  induction d generalizing l h with
  | zero =>
    simp only [Nat.pow_zero] at width
    have eq : l = h := by omega
    subst h
    exact accepts_bound _ _ _ _ _ _ (le l (Fin.le_refl _) (Fin.le_refl _))
  | succ d ih =>
    by_cases e : l.val < h.val
    · rw [Nat.pow_succ] at width
      let m : Fin (n+1) := ⟨(l.val+h.val)/2,by omega⟩
      let r : Fin (n+1) := ⟨(l.val+h.val)/2+1,by omega⟩
      have splitEq : (chain n).split l h = some (m,r) := by
        simp only [chain,bisect,dif_pos e,m,r]
      have hm : m.val = (l.val+h.val)/2 := rfl
      have hr : r.val = (l.val+h.val)/2 + 1 := rfl
      have left := ih l m (by omega) (by omega)
        (fun x a b => le x a (by omega))
      have right := ih r h (by omega) (by omega)
        (fun x a b => le x (by omega) b)
      simp [verify,splitEq,left,right,le l (Fin.le_refl _) ord,le h ord (Fin.le_refl _)]
    · have eq : l = h := by omega
      subst h
      exact accepts_bound _ _ _ _ _ _ (le l (Fin.le_refl _) (Fin.le_refl _))

theorem chain_iff {f g : Fin (n+1) → Fin (n+1)} (hf : Mono f) (hg : Mono g) :
    verify (chain n) f g (chain n).depth 0 (Fin.last n) = true ↔ ∀ x, f x ⊑ g x := by
  constructor
  · exact fun ok x => sound _ hf hg _ _ _ ok x (Fin.zero_le _) (Fin.le_last _)
  · intro h
    refine complete f g _ _ _ (Fin.zero_le _) ?_ (fun x _ _ => h x)
    change n - 0 < 2 ^ (if n = 0 then 0 else n.log2 + 1)
    rw [Nat.sub_zero]
    split
    · subst n; decide
    · exact Nat.lt_log2_self

open RankQuery RankQueryFinishTrace

/-- The executable comparison recognizes exactly the response order.
Transition inclusion is a separate requirement of the selector. -/
theorem compare_chain_iff {k : Nat} (I : Instance k) (T : Test k (Fin (n+1)))
    (B : Reference k) (a : Bool) (q p : Fin k) :
    test (Live.probe I T B a) (chain n).depth (compareAt I T B a (chain n)) q p = true ↔
      Live.stop I T B a q ⊑ Live.stop I T B a p := by
  rw [compare_eq]
  have e := chain_iff (Live.increasing I T B a q) (Live.increasing I T B a p)
  exact ⟨fun h => ⟨e.mp h,e.mp h⟩,fun h => e.mpr h.1⟩

end Subtail.FP.Overlap
