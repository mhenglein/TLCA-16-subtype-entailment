import Std

/-! Explicit finite enumerations and least solutions, using only the Lean standard library. -/
namespace Subtail.FP

class Dom (D : Type) where
  le : D → D → Prop
  dec : ∀ a b, Decidable (le a b)
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  anti : ∀ {a b}, le a b → le b a → a = b
  bot : D
  low : ∀ a, le bot a

infix:50 " ⊑ " => Dom.le
instance {D : Type} [Dom D] (a b : D) : Decidable (a ⊑ b) := Dom.dec a b

class EnumF (D : Type) where
  generate : Unit → List D
  mem : ∀ a, a ∈ generate ()
  decEq : DecidableEq D

abbrev EnumF.all {D : Type} [EnumF D] := EnumF.generate (D := D) ()

variable {D E : Type}

abbrev Mono [Dom D] [Dom E] (f : D → E) := ∀ ⦃a b⦄, a ⊑ b → f a ⊑ f b

instance : EnumF Bool := ⟨fun _ => [false,true], by intro a; cases a <;> simp, inferInstance⟩
instance (n : Nat) : EnumF (Fin n) := ⟨fun _ => List.finRange n, List.mem_finRange, inferInstance⟩

instance [EnumF D] [EnumF E] : EnumF (D × E) where
  generate _ := EnumF.all.flatMap fun a => EnumF.all.map fun b => (a,b)
  mem := by
    rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a,EnumF.mem _,List.mem_map.mpr ⟨b,EnumF.mem _,rfl⟩⟩
  decEq := by
    letI : DecidableEq D := EnumF.decEq
    letI : DecidableEq E := EnumF.decEq
    infer_instance

def allDec [EnumF D] (p : D → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (EnumF.all.all (fun x => decide (p x)) = true) (by simp [EnumF.all, EnumF.mem])

instance : Dom Bool where
  le a b := a = true → b = true
  dec := fun a b => inferInstanceAs (Decidable (a = true → b = true))
  refl := fun _ h => h
  trans := fun h g x => g (h x)
  anti := by intro a b h g; cases a <;> cases b <;> simp_all
  bot := false
  low := by intro a h; cases h

instance [Dom D] [Dom E] : Dom (D × E) where
  le a b := a.1 ⊑ b.1 ∧ a.2 ⊑ b.2
  dec := fun a b => inferInstanceAs (Decidable (a.1 ⊑ b.1 ∧ a.2 ⊑ b.2))
  refl := fun _ => ⟨Dom.refl _, Dom.refl _⟩
  trans := fun h g => ⟨Dom.trans h.1 g.1, Dom.trans h.2 g.2⟩
  anti := fun h g => Prod.ext (Dom.anti h.1 g.1) (Dom.anti h.2 g.2)
  bot := (Dom.bot,Dom.bot)
  low := fun _ => ⟨Dom.low _, Dom.low _⟩

instance [EnumF D] [Dom E] : Dom (D → E) where
  le a b := ∀ i, a i ⊑ b i
  dec := fun a b => allDec fun i => a i ⊑ b i
  refl := fun _ _ => Dom.refl _
  trans := fun h g i => Dom.trans (h i) (g i)
  anti := fun h g => funext fun i => Dom.anti (h i) (g i)
  bot := fun _ => Dom.bot
  low := fun _ _ => Dom.low _

section Tables
variable [EnumF D] [EnumF E] [Dom E]
local instance de : DecidableEq D := EnumF.decEq

def tables : List D → List (D → E)
  | [] => [fun _ => Dom.bot]
  | i :: rest => (tables rest).flatMap fun f =>
      EnumF.all.map fun y j => if j = i then y else f j

theorem on_list (f : D → E) (xs : List D) :
    ∃ g ∈ tables xs, ∀ i ∈ xs, g i = f i := by
  induction xs with
  | nil => exact ⟨_, List.mem_cons_self, by simp⟩
  | cons i xs ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨_, List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f i,EnumF.mem _,rfl⟩⟩, ?_⟩
    intro j hj
    by_cases he : j = i
    · subst j; simp
    · simp only [if_neg he]
      exact h j ((List.mem_cons.mp hj).resolve_left he)

instance : EnumF (D → E) where
  generate _ := tables EnumF.all
  mem := by
    intro f
    obtain ⟨g,hg,h⟩ := on_list f EnumF.all
    rwa [← show g = f from funext fun i => h i (EnumF.mem _)]
  decEq := by
    letI : DecidableEq E := EnumF.decEq
    intro f g
    letI : Decidable (∀ i, f i = g i) := allDec _
    exact decidable_of_iff (∀ i, f i = g i)
      (Iff.intro funext (fun e i => congrFun e i))
end Tables

variable [Dom D] [EnumF D]

def seq (f : D → D) : Nat → D
  | 0 => Dom.bot
  | n+1 => f (seq f n)

def mu (f : D → D) := seq f (EnumF.all (D := D)).length

variable {f g : D → D}

theorem mu_ind (P : D → Prop) (h0 : P Dom.bot) (hs : ∀ x, P x → P (f x)) :
    P (mu f) := by
  unfold mu
  generalize (EnumF.all (D := D)).length = n
  induction n with
  | zero => exact h0
  | succ n ih => exact hs _ ih

theorem mu_bound {z : D} (hz : ∀ x, x ⊑ z → f x ⊑ z) : mu f ⊑ z :=
  mu_ind (fun x => x ⊑ z) (Dom.low _) hz

theorem mu_le {z : D} (hf : Mono f) (hz : f z ⊑ z) : mu f ⊑ z :=
  mu_bound fun _ h => Dom.trans (hf h) hz

/-- Count entries at or above x. Duplicates are harmless. -/
def above (x : D) : List D → Nat
  | [] => 0
  | y :: ys => above x ys + if x ⊑ y then 1 else 0

omit [EnumF D] in
theorem above_length (x : D) (l : List D) : above x l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y ys ih => rw [above, List.length_cons]; split <;> omega

theorem above_step {x y : D} (h : x ⊑ y) (hne : x ≠ y) (l : List D) :
    above y l ≤ above x l ∧ (x ∈ l → above y l < above x l) := by
  letI : DecidableEq D := EnumF.decEq
  induction l with
  | nil => simp [above]
  | cons z zs ih =>
    rw [above, above]
    rcases Decidable.em (x = z) with eq | eq
    · subst z
      have hn : ¬ y ⊑ x := fun hy => hne (Dom.anti h hy)
      rw [if_pos (Dom.refl x), if_neg hn, Nat.add_zero]
      have lt := Nat.lt_succ_of_le ih.1
      exact ⟨Nat.le_of_lt lt, fun _ => lt⟩
    · simp only [List.mem_cons, eq, false_or]
      have hb : (if y ⊑ z then 1 else 0 : Nat) ≤ (if x ⊑ z then 1 else 0 : Nat) := by
        rcases Decidable.em (y ⊑ z) with hz | hz
        · rw [if_pos hz, if_pos (Dom.trans h hz)]; exact Nat.le_refl _
        · rw [if_neg hz]; exact Nat.zero_le _
      refine ⟨Nat.add_le_add ih.1 hb, fun hm => ?_⟩
      exact Nat.add_lt_add_of_lt_of_le (ih.2 hm) hb

theorem mu_eq (hf : Mono f) : mu f = f (mu f) := by
  letI : DecidableEq D := EnumF.decEq
  let l := EnumF.all (D := D)
  have up : ∀ i, seq f i ⊑ seq f (i+1) := by
    intro i
    induction i with
    | zero => exact Dom.low _
    | succ _ ih => exact hf ih
  have bound (i : Nat) : seq f i = seq f (i+1) ∨ i + above (seq f i) l ≤ l.length := by
    induction i with
    | zero => exact .inr (by rw [Nat.zero_add]; exact above_length _ _)
    | succ i ih =>
      rcases Decidable.em (seq f i = seq f (i+1)) with he | he
      · exact .inl (congrArg f he)
      · have hb := ih.resolve_left he
        have hs := (above_step (up i) he l).2 (EnumF.mem _)
        exact .inr (by omega)
  change seq f l.length = seq f (l.length+1)
  apply Decidable.byContradiction
  intro h
  have hb := (bound l.length).resolve_left h
  have hs := (above_step (up l.length) h l).2 (EnumF.mem _)
  omega

theorem mu_mono (hf : Mono f) (hg : Mono g) (h : ∀ x, f x ⊑ g x) : mu f ⊑ mu g :=
  mu_le hf (Dom.trans (h _) (by rw [← mu_eq hg]; exact Dom.refl _))

theorem seq_le (hf : Mono f) (n : Nat) : seq f n ⊑ mu f := by
  induction n with
  | zero => exact Dom.low _
  | succ _ ih => exact Dom.trans (hf ih) (by rw [← mu_eq hf]; exact Dom.refl _)

/-- Stop at the first stable assignment. The size of the whole assignment
space is used only in the termination proof and is never evaluated here. -/
def settle (f : D → D) (hf : Mono f) (n : Nat)
    (hn : n ≤ (EnumF.all (D := D)).length) : {x : D // x = mu f} :=
  if h : f (seq f n) ⊑ seq f n then
    ⟨seq f n, Dom.anti (seq_le hf n) (mu_le hf h)⟩
  else
    have lt : n < (EnumF.all (D := D)).length := by
      apply Nat.lt_of_le_of_ne hn
      intro he
      apply h
      rw [he]
      change f (mu f) ⊑ mu f
      rw [← mu_eq hf]
      exact Dom.refl _
    settle f hf (n+1) lt
termination_by (EnumF.all (D := D)).length - n
decreasing_by omega

end Subtail.FP
