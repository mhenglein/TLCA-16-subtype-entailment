import Subtail.FPOverlapEval

/-! A finite pointed poset with two incomparable positive arms.

The common bottom is useful to the fixed-point code.  The two positive
chains witness that a finite response domain need not have a greatest
element. -/
namespace Subtail.FP.PosetArms

open Nest RankQuery

structure Arm (n : Nat) where
  val : Fin (16 * n + 16 + 1)
deriving DecidableEq

def cut (n : Nat) : Nat := 8 * n + 8

def sameArm (n a b : Nat) : Prop :=
  (a ≤ cut n ∧ b ≤ cut n) ∨ (cut n < a ∧ cut n < b)

def armLe (n : Nat) (a b : Arm n) : Prop :=
  a.val.val = 0 ∨ (a.val.val ≤ b.val.val ∧ sameArm n a.val.val b.val.val)

theorem armLe_refl {n : Nat} (a : Arm n) : armLe n a a := by
  by_cases h : a.val.val = 0
  · exact Or.inl h
  · right
    refine ⟨Nat.le_refl _, ?_⟩
    by_cases hcut : a.val.val ≤ cut n
    · exact Or.inl ⟨hcut, hcut⟩
    · exact Or.inr ⟨by omega, by omega⟩

theorem armLe_trans {n : Nat} {a b c : Arm n}
    (h : armLe n a b) (g : armLe n b c) : armLe n a c := by
  rcases h with ha | ⟨hab, habarm⟩
  · exact Or.inl ha
  · by_cases ha0 : a.val.val = 0
    · exact Or.inl ha0
    · have hb : b.val.val ≠ 0 := by
        intro hb
        omega
      rcases g with hb0 | ⟨hbc, hbcarm⟩
      · exact False.elim (hb hb0)
      · right
        refine ⟨Nat.le_trans hab hbc, ?_⟩
        rcases habarm with hfirst | hsecond <;>
          rcases hbcarm with hfirst' | hsecond'
        · exact Or.inl ⟨by omega, by omega⟩
        · exfalso
          omega
        · exfalso
          omega
        · exact Or.inr ⟨by omega, by omega⟩

theorem armLe_anti {n : Nat} {a b : Arm n}
    (h : armLe n a b) (g : armLe n b a) : a = b := by
  rcases h with ha | ⟨hab, _⟩
  · rcases g with hb | ⟨hba, _⟩
    · apply congrArg Arm.mk
      apply Fin.ext
      omega
    · apply congrArg Arm.mk
      apply Fin.ext
      omega
  · rcases g with hb | ⟨hba, _⟩
    · apply congrArg Arm.mk
      apply Fin.ext
      omega
    · apply congrArg Arm.mk
      apply Fin.ext
      omega

instance (n : Nat) : Dom (Arm n) where
  le := armLe n
  dec := by
    intro a b
    unfold armLe sameArm cut
    infer_instance
  refl := armLe_refl
  trans := armLe_trans
  anti := armLe_anti
  bot := ⟨0, by omega⟩
  low := by
    intro a
    exact Or.inl rfl

instance (n : Nat) : EnumF (Arm n) where
  generate _ := (List.finRange (16 * n + 16 + 1)).map Arm.mk
  mem := by
    intro a
    exact List.mem_map.mpr ⟨a.val, List.mem_finRange _, by cases a; rfl⟩
  decEq := inferInstance

instance (n : Nat) : Nest.Code (Arm n) where
  encode a := [a.val.val]
  inj := by
    intro x y h
    apply congrArg Arm.mk
    apply Fin.ext
    exact List.cons.inj h |>.1

def topLeft (n : Nat) : Arm n :=
  ⟨8 * n + 8, by omega⟩

def topRight (n : Nat) : Arm n :=
  ⟨16 * n + 16, by omega⟩

theorem no_greatest (n : Nat) : ¬ ∃ z : Arm n, ∀ x : Arm n, x ⊑ z := by
  rintro ⟨z, hz⟩
  by_cases hcut : z.val.val ≤ cut n
  · have h := hz (topRight n)
    change armLe n (topRight n) z at h
    dsimp [armLe, sameArm, cut, topRight] at h
    have hcut' : z.val.val ≤ 8 * n + 8 := by simpa [cut] using hcut
    rcases h with hzero | ⟨hval, _⟩ <;> omega
  · have h := hz (topLeft n)
    change armLe n (topLeft n) z at h
    dsimp [armLe, sameArm, cut, topLeft] at h
    have hcut' : ¬ z.val.val ≤ 8 * n + 8 := by simpa [cut] using hcut
    rcases h with hzero | ⟨hval, harm⟩
    · omega
    · rcases harm with hfirst | hsecond <;> omega

def offset (n : Nat) (q : Fin (n + 4)) : Nat :=
  if q.val = n + 3 then 4 * (n + 1) else q.val - 3

def responseVal (n : Nat) (q : Fin (n + 4)) (x : Arm n) : Nat :=
  x.val.val / 4 + offset n q

theorem responseVal_le_cut (n : Nat) (q : Fin (n + 4)) (x : Arm n) :
    responseVal n q x ≤ cut n := by
  have hx := x.val.isLt
  have hq := q.isLt
  unfold responseVal offset cut
  by_cases h : q.val = n + 3 <;> simp [h] <;> omega

def responseAt (n : Nat) (q : Fin (n + 4)) (x : Arm n) : Arm n :=
  ⟨responseVal n q x, by
    have h := responseVal_le_cut n q x
    unfold cut at h
    omega⟩

theorem responseAt_mono (n : Nat) (q : Fin (n + 4)) {x y : Arm n}
    (hxy : x ⊑ y) : responseAt n q x ⊑ responseAt n q y := by
  change armLe n x y at hxy
  change armLe n (responseAt n q x) (responseAt n q y)
  unfold armLe
  dsimp [responseAt]
  have hx := responseVal_le_cut n q x
  have hy := responseVal_le_cut n q y
  rcases hxy with hzero | ⟨hnum, _⟩
  · right
    refine ⟨?_, Or.inl ⟨hx, hy⟩⟩
    unfold responseVal at *
    omega
  · right
    refine ⟨?_, Or.inl ⟨hx, hy⟩⟩
    have hdiv : x.val.val / 4 ≤ y.val.val / 4 := Nat.div_le_div_right hnum
    unfold responseVal at *
    exact Nat.add_le_add_right hdiv _

def response (n : Nat) : Test (n + 4) (Arm n) where
  rule c r := if c.isEnd then responseAt n c.state (r (.K true)) else r .S
  mono := by
    intro c x y hxy
    split
    · exact responseAt_mono n c.state (hxy _)
    · exact hxy _
  ok x := decide (4 * (n + 1) ≤ x.val.val)
  up := by
    intro x y hxy hx
    change armLe n x y at hxy
    rcases hxy with hzero | ⟨hnum, _⟩
    · have : ¬ 4 * (n + 1) ≤ x.val.val := by omega
      exact False.elim (this (of_decide_eq_true hx))
    · apply decide_eq_true
      have hx' := of_decide_eq_true hx
      omega

#print axioms no_greatest
#print axioms response

end Subtail.FP.PosetArms
