import Subtail.FPMax
import Subtail.FPTest

/-! Canonical antichains. Sorting is only for uniqueness of representation.
Order comparisons use the stored generators, never the ambient universe. -/
namespace Subtail.FP.Nest
class Code (A : Type) where
  encode : A → List Nat
  inj : ∀ {x y}, encode x = encode y → x = y

open Code
variable {A B : Type}

instance : Code Bool where
  encode b := [b.toNat]
  inj := by intro x y h; cases x <;> cases y <;> simp_all

instance (n : Nat) : Code (Fin n) where
  encode x := [x.val]
  inj := by intro x y h; exact Fin.ext (List.cons.inj h).1

def packCode (x y : List Nat) := x.length :: (x ++ y)

theorem unpack {x y u v : List Nat} (h : packCode x y = packCode u v) :
    x = u ∧ y = v := List.append_inj (List.cons.inj h).2 (List.cons.inj h).1

instance [Code A] [Code B] : Code (A × B) where
  encode x := packCode (encode x.1) (encode x.2)
  inj := fun h => Prod.ext (inj (unpack h).1) (inj (unpack h).2)

def codes [Code A] : List A → List Nat
  | [] => []
  | x::xs => packCode (encode x) (codes xs)

theorem codes_inj [Code A] {xs ys : List A} (h : codes xs = codes ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [codes,packCode]
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [codes] at h
      rw [inj (unpack h).1, ih (unpack h).2]

instance (n : Nat) [Code A] : Code (Fin n → A) where
  encode f := codes ((List.finRange n).map f)
  inj := by
    intro f g h
    exact funext fun i => List.map_inj_left.mp (codes_inj h) i (List.mem_finRange i)

-- Work directly with strict lexicographic order so the finite comparison
-- proofs require no classical choice.
private theorem code_anti {xs ys : List Nat} (h : xs ≤ ys) (g : ys ≤ xs) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => exact False.elim (g .nil)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (h .nil)
    | cons y ys =>
      have e := Nat.le_antisymm (Nat.le_of_not_lt fun a => h (.rel a))
        (Nat.le_of_not_lt fun a => g (.rel a))
      subst y
      exact congrArg (x :: ·) (ih (fun a => h (.cons a)) (fun a => g (.cons a)))

private theorem code_trans {x y z : List Nat} (h : x ≤ y) (g : y ≤ z) : x ≤ z := by
  by_cases a : x < y
  · exact fun b => g (List.lt_trans b a)
  · exact code_anti h a ▸ g

private theorem code_total (x y : List Nat) : x ≤ y ∨ y ≤ x := by
  by_cases h : x < y
  · exact .inl (fun g => List.lex_irrefl Nat.lt_irrefl x (List.lt_trans h g))
  · exact .inr h

variable [Dom A] [Code A]
def before (x y : A) : Bool := decide (encode x ≤ encode y)

structure Box (A : Type) [Dom A] [Code A] where
  items : List A
  anti : Max.Antichain items
  sorted : items.Pairwise fun x y => before x y = true

def box (xs : List A) : Box A where
  items := (Max.thin true xs).mergeSort before
  anti := (List.Perm.pairwise_iff (fun {_ _} h => And.symm h)
    (List.mergeSort_perm _ before)).mpr (Max.maximal _)
  sorted := List.pairwise_mergeSort
    (by
      intro a b c h g
      simp only [before,decide_eq_true_eq] at *
      exact code_trans h g)
    (by
      intro a b
      simp only [before,Bool.or_eq_true,decide_eq_true_eq]
      exact code_total _ _) _

theorem box_mem {x : A} {xs : List A} (h : x ∈ (box xs).items) : x ∈ xs :=
  Max.survivor true (List.mem_mergeSort.mp h)

theorem box_cover {x : A} {xs : List A} (h : x ∈ xs) : ∃ y ∈ (box xs).items, x ⊑ y := by
  obtain ⟨y,hy,le⟩ := Max.kept true h
  exact ⟨y,List.mem_mergeSort.mpr hy,le⟩

omit [Code A] in
theorem antichain_eq {l : List A} (h : Max.Antichain l) {x y : A}
    (hx : x ∈ l) (hy : y ∈ l) (le : x ⊑ y) : x = y := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx₁ <;> rcases List.mem_cons.mp hy with rfl | hy₁
    · rfl
    · exact False.elim ((head _ hy₁).1 le)
    · exact False.elim ((head _ hx₁).2 le)
    · exact ih tail hx₁ hy₁

theorem box_anti (s : Box A) {x y : A} (hx : x ∈ s.items) (hy : y ∈ s.items)
    (le : x ⊑ y) : x = y := antichain_eq s.anti hx hy le

def Incl (s t : Box A) := ∀ x ∈ s.items, ∃ y ∈ t.items, x ⊑ y

theorem member_of_incl {s t : Box A} (h : Incl s t) (g : Incl t s) {x : A}
    (hx : x ∈ s.items) : x ∈ t.items := by
  obtain ⟨y,hy,le⟩ := h x hx
  obtain ⟨z,hz,le'⟩ := g y hy
  have e := box_anti s hx hz (Dom.trans le le')
  exact (Dom.anti le (Dom.trans le' (sub_of_eq e.symm))).symm ▸ hy

omit [Dom A] in
private theorem sorted_unique {xs ys : List A}
    (s : xs.Pairwise fun x y => before x y = true)
    (t : ys.Pairwise fun x y => before x y = true)
    (u : xs.Nodup) (v : ys.Nodup) (same : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => cases ((same y).mpr (.head _))
  | cons x xs ih =>
    cases ys with
    | nil => cases ((same x).mp (.head _))
    | cons y ys =>
      obtain ⟨sx,s⟩ := List.pairwise_cons.mp s
      obtain ⟨ty,ts⟩ := List.pairwise_cons.mp t
      have e : x = y := by
        rcases List.mem_cons.mp ((same x).mp (.head _)) with e | hx
        · exact e
        rcases List.mem_cons.mp ((same y).mpr (.head _)) with e | hy
        · exact e.symm
        exact inj (code_anti (of_decide_eq_true (sx y hy)) (of_decide_eq_true (ty x hx)))
      subst y
      obtain ⟨ux,u⟩ := List.nodup_cons.mp u
      obtain ⟨vx,v⟩ := List.nodup_cons.mp v
      refine congrArg (x :: ·) (ih s ts u v fun a => ?_)
      by_cases ha : encode a = encode x
      · simp [inj ha,ux,vx]
      · simpa [show a ≠ x from fun e => ha (congrArg encode e)] using same a

theorem box_unique {s t : Box A} (h : Incl s t) (g : Incl t s) : s = t := by
  have nd (u : Box A) : u.items.Nodup :=
    List.Pairwise.imp (fun {_ _} hh e => hh.1 (sub_of_eq e)) u.anti
  have eq := sorted_unique s.sorted t.sorted (nd s) (nd t)
    (fun _ => ⟨member_of_incl h g,member_of_incl g h⟩)
  cases s; cases t; cases eq; rfl

instance : Dom (Box A) where
  le := Incl
  dec s t := decidable_of_iff (s.items.all (Max.covers t.items) = true)
    (by simp [Incl])
  refl s x h := ⟨x,h,Dom.refl _⟩
  trans := by
    intro s t u h g x hx
    obtain ⟨y,hy,le⟩ := h x hx
    obtain ⟨z,hz,le'⟩ := g y hy
    exact ⟨z,hz,Dom.trans le le'⟩
  anti := box_unique
  bot := ⟨[],.nil,.nil⟩
  low := by intro s x h; cases h

theorem box_le {s t : Box A} : s ⊑ t ↔ ∀ x ∈ s.items, ∃ y ∈ t.items, x ⊑ y := Iff.rfl
theorem bot_items : (Dom.bot : Box A).items = [] := rfl

instance : Code (Box A) where
  encode s := codes s.items
  inj := by
    intro x y h
    have e := codes_inj h
    cases x; cases y; cases e; rfl

instance [EnumF A] : EnumF (Box A) where
  generate _ := (EnumF.all (D := A → Bool)).map fun f => box (EnumF.all.filter f)
  mem := by
    intro s
    letI : DecidableEq A := EnumF.decEq
    let f := fun a => decide (a ∈ s.items)
    refine List.mem_map.mpr ⟨f,EnumF.mem _,box_unique ?_ ?_⟩
    · intro x hx
      exact ⟨x,of_decide_eq_true (List.mem_filter.mp (box_mem hx)).2,Dom.refl _⟩
    · intro x hx
      exact box_cover (List.mem_filter.mpr ⟨EnumF.mem _,decide_eq_true hx⟩)
  decEq s t := decidable_of_iff (s ⊑ t ∧ t ⊑ s)
    ⟨fun h => Dom.anti h.1 h.2,fun h => ⟨sub_of_eq h,sub_of_eq h.symm⟩⟩

end Subtail.FP.Nest
