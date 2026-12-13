import Std

/-! Exact pointwise comparison on a finite preorder. A covering list is
enough. No bottom, top, linear order or decidable equality is required. -/
namespace Subtail.FP.Poset
variable {A B : Type} (le : A → A → Prop) [DecidableRel le]

/-- The scan chooses an actual upper endpoint for the head. -/
def climb : A → List A → A
  | l, [] => l
  | l, x :: xs => climb (if le l x then x else l) xs

theorem climb_spec (refl : ∀ x, le x x) (trans : ∀ {x y z}, le x y → le y z → le x z)
    (l : A) (xs : List A) : le l (climb le l xs) ∧ climb le l xs ∈ l :: xs := by
  induction xs generalizing l with
  | nil => exact ⟨refl l,List.mem_cons_self⟩
  | cons x xs ih =>
    rw [climb]
    split
    · rename_i h
      exact ⟨trans h (ih x).1,List.mem_cons_of_mem _ (ih x).2⟩
    · exact ⟨(ih l).1,List.mem_cons.mpr ((List.mem_cons.mp (ih l).2).imp_right (List.mem_cons_of_mem x))⟩

def inside (l h x : A) := decide (le l x ∧ le x h)

/- Grouping is independent of both response functions. Each child
is delayed separately, so a successful bound skips the interior. -/
set_option genSizeOfSpec false in
inductive Groups (A : Type) where
  | empty
  | node (l h : A) (inner outer : Thunk (Groups A))

def build : Nat → List A → Groups A
  | 0, _ | _, [] => .empty
  | d+1, l :: xs =>
    let h := climb le l xs
    .node l h
      (Thunk.mk fun _ => build d (xs.filter fun x => inside le l h x && !decide (le h x)))
      (Thunk.mk fun _ => build d (xs.filter fun x => !inside le l h x))

variable (r : B → B → Prop) [DecidableRel r] (f g : A → B)

def run : Nat → Groups A → Bool
  | _, .empty => true
  | 0, .node .. => false
  | d+1, .node l h inner outer =>
    (decide (r (f h) (g l)) ||
      (decide (r (f l) (g l)) && decide (r (f h) (g h)) && run d inner.get)) &&
      run d outer.get

variable (refl : ∀ x, le x x) (trans : ∀ {x y z}, le x y → le y z → le x z)
    (step : ∀ {x y z}, r x y → r y z → r x z)
    (hf : ∀ {x y}, le x y → r (f x) (f y)) (hg : ∀ {x y}, le x y → r (g x) (g y))

include refl trans step hf hg in
theorem run_iff (d : Nat) (xs : List A) (enough : xs.length ≤ d) :
    run r f g d (build le d xs) = true ↔ ∀ x ∈ xs, r (f x) (g x) := by
  induction d generalizing xs with
  | zero =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    subst xs
    simp [build,run]
  | succ d ih =>
    cases xs with
    | nil => simp [build,run]
    | cons l xs =>
      let h := climb le l xs
      have bounds : le l h ∧ h ∈ l :: xs := climb_spec le refl trans l xs
      let mid := xs.filter fun x => inside le l h x && !decide (le h x)
      let rest := xs.filter fun x => !inside le l h x
      have len : xs.length ≤ d := Nat.le_of_succ_le_succ enough
      have a := ih mid (Nat.le_trans (List.length_filter_le _ _) len)
      have b := ih rest (Nat.le_trans (List.length_filter_le _ _) len)
      change ((decide (r (f h) (g l)) ||
        (decide (r (f l) (g l)) && decide (r (f h) (g h)) &&
          run r f g d (build le d mid))) && run r f g d (build le d rest)) = true ↔ _
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,a,b]
      constructor
      · rintro ⟨pass,out⟩ x hx
        rcases List.mem_cons.mp hx with first | tail
        · subst x
          exact pass.elim (fun e => step (hf bounds.1) e) (fun e => e.1.1)
        by_cases inCell : le l x ∧ le x h
        · rcases pass with bound | ⟨checks,recurse⟩
          · exact step (hf inCell.2) (step bound (hg inCell.1))
          by_cases eqv : le h x
          · exact step (hf inCell.2) (step checks.2 (hg eqv))
          · exact recurse x (List.mem_filter.mpr ⟨tail,by simp [inside,inCell,eqv]⟩)
        · exact out x (List.mem_filter.mpr ⟨tail,by simp [inside,inCell]⟩)
      · intro all
        exact ⟨Or.inr ⟨⟨all l List.mem_cons_self,all h bounds.2⟩,
          fun x hx => all x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)⟩,
          fun x hx => all x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)⟩

def decideOn (xs : List A) := run r f g xs.length (build le xs.length xs)

include refl trans step hf hg in
theorem decideOn_iff (xs : List A) (cover : ∀ x, x ∈ xs) :
    decideOn le r f g xs = true ↔ ∀ x, r (f x) (g x) := by
  rw [decideOn,run_iff le r f g refl trans step hf hg _ _ (Nat.le_refl _)]
  exact ⟨fun h x => h x (cover x),fun h x _ => h x⟩

end Subtail.FP.Poset
