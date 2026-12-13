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
  all : List D
  mem : ∀ a, a ∈ all
  decEq : DecidableEq D

variable {D E : Type}

abbrev Mono [Dom D] [Dom E] (f : D → E) := ∀ ⦃a b⦄, a ⊑ b → f a ⊑ f b

instance : EnumF Bool := ⟨[false,true], by intro a; cases a <;> simp, inferInstance⟩
instance (n : Nat) : EnumF (Fin n) := ⟨List.finRange n, List.mem_finRange, inferInstance⟩

instance [EnumF D] [EnumF E] : EnumF (D × E) where
  all := EnumF.all.flatMap fun a => EnumF.all.map fun b => (a,b)
  mem := by
    rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a,EnumF.mem _,List.mem_map.mpr ⟨b,EnumF.mem _,rfl⟩⟩
  decEq := by
    letI : DecidableEq D := EnumF.decEq
    letI : DecidableEq E := EnumF.decEq
    infer_instance

def allDec [EnumF D] (p : D → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (EnumF.all.all (fun x => decide (p x)) = true) (by simp [EnumF.mem])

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
  all := tables EnumF.all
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
end Subtail.FP
namespace Subtail.FP
variable {D : Type} [Dom D] [EnumF D]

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

theorem mu_eq (hf : Mono f) : mu f = f (mu f) := by
  let n := (EnumF.all (D := D)).length
  have up : ∀ i, seq f i ⊑ seq f (i+1) := by
    intro i
    induction i with
    | zero => exact Dom.low _
    | succ _ ih => exact hf ih
  have inc {i j} (h : i ≤ j) : seq f i ⊑ seq f j := by
    induction h with
    | refl => exact Dom.refl _
    | step _ ih => exact Dom.trans ih (up _)
  have stay {i j} (h : i ≤ j) (e : seq f i = seq f (i+1)) :
      seq f j = seq f (j+1) := by
    induction h with
    | refl => exact e
    | step _ ih => exact congrArg f ih
  change seq f n = seq f (n+1)
  apply Classical.byContradiction
  intro h
  have hn : ((List.range (n+1)).map (seq f)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j hi _ hij e
    apply h
    apply stay (Nat.le_of_lt_succ (List.mem_range.mp hi))
    apply Dom.anti (up i)
    exact Dom.trans (inc (i := i+1) (j := j) hij) (by rw [e]; exact Dom.refl _)
  have bound := hn.length_le_of_subset (l₂ := EnumF.all) (fun _ _ => EnumF.mem _)
  rw [List.length_map, List.length_range] at bound
  exact Nat.not_succ_le_self n bound

theorem mu_mono (hf : Mono f) (hg : Mono g) (h : ∀ x, f x ⊑ g x) : mu f ⊑ mu g :=
  mu_le hf (Dom.trans (h _) (by rw [← mu_eq hg]; exact Dom.refl _))

end Subtail.FP
