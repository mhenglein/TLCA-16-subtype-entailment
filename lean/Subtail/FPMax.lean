import Subtail.FPDomain

/-! Finite saturation by lists of maximal elements. The control mode
(`prune = false`) deletes only duplicates, with the same stopping test. -/
namespace Subtail.FP.Max
variable {A K : Type} [Dom A]

def covers (xs : List A) (a : A) := xs.any fun b => decide (a ⊑ b)

@[simp] theorem covers_iff {xs : List A} {a : A} :
    covers xs a = true ↔ ∃ b ∈ xs, a ⊑ b := by simp [covers]

def discard (prune : Bool) (a b : A) :=
  decide (a ⊑ b) && (prune || decide (b ⊑ a))

theorem discard_le {prune : Bool} {a b : A} (h : discard prune a b = true) : a ⊑ b :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

def thin (prune : Bool) : List A → List A
  | [] => []
  | a :: xs =>
    let ys := thin prune xs
    if ys.any (discard prune a) then ys
    else a :: ys.filter (fun b => !discard prune b a)

theorem survivor (prune : Bool) {a : A} {xs : List A} (h : a ∈ thin prune xs) : a ∈ xs := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    simp only [thin] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right fun hm => ih (List.mem_filter.mp hm).1)

theorem kept (prune : Bool) {a : A} {xs : List A} (h : a ∈ xs) :
    ∃ b ∈ thin prune xs, a ⊑ b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [thin]
    split
    · rename_i hs
      rcases List.mem_cons.mp h with rfl | hm
      · obtain ⟨b,hb,hle⟩ := List.any_eq_true.mp hs
        exact ⟨b,hb,discard_le hle⟩
      · exact ih hm
    · rcases List.mem_cons.mp h with rfl | hm
      · exact ⟨_,List.mem_cons_self,Dom.refl _⟩
      obtain ⟨b,hb,hle⟩ := ih hm
      by_cases hd : discard prune b x = true
      · exact ⟨_,List.mem_cons_self,Dom.trans hle (discard_le hd)⟩
      · exact ⟨b,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hb,by simp [hd]⟩),hle⟩

def Antichain (xs : List A) := xs.Pairwise fun a b => ¬ a ⊑ b ∧ ¬ b ⊑ a

theorem maximal (xs : List A) : Antichain (thin true xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    simp only [thin]
    split
    · exact ih
    · rename_i hn
      refine List.pairwise_cons.mpr ⟨?_, List.Pairwise.filter _ ih⟩
      intro b hb
      obtain ⟨hm,hf⟩ := List.mem_filter.mp hb
      refine ⟨fun h => hn (List.any_eq_true.mpr ⟨b,hm,by simp [discard,h]⟩), ?_⟩
      simpa [discard] using hf

variable [EnumF K]

/-- Materialize the finite key space once per round. Never tabulate A. -/
def materialize {V : Type} (f : K → V) := EnumF.all.map fun k => (k,f k)

def read {V : Type} (defaultValue : V) (entries : List (K × V)) : K → V :=
  fun k => ((entries.find? fun e => @decide (e.1 = k) (EnumF.decEq _ _)).map Prod.snd).getD defaultValue

@[simp] theorem cache_eq {V : Type} (v : V) (f : K → V) : read v (materialize f) = f := by
  letI : DecidableEq K := EnumF.decEq
  funext k
  unfold read materialize
  generalize he : List.find? _ _ = r
  cases r with
  | none =>
    exact False.elim ((List.find?_eq_none.mp he) (k,f k)
      (List.mem_map.mpr ⟨k,EnumF.mem _,rfl⟩) (decide_eq_true rfl))
  | some e =>
    have heq := List.find?_some he
    have hk : e.1 = k := of_decide_eq_true heq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    exact congrArg f hk

abbrev State (K A : Type) := K → List A
def down (s : State K A) (k : K) := covers (s k)

def closed (s new : State K A) :=
  EnumF.all.all fun k => (new k).all (covers (s k))

@[simp] theorem closed_iff {s new : State K A} :
    closed s new = true ↔ ∀ k a, a ∈ new k → ∃ b ∈ s k, a ⊑ b := by
  simp [closed, EnumF.all, EnumF.mem]

def grow (prune : Bool) (s new : State K A) :=
  fun k => thin prune (new k ++ s k)

theorem grow_le [EnumF A] (prune : Bool) (s new : State K A) :
    down s ⊑ down (grow prune s new) := by
  intro k a h
  obtain ⟨b,hb,hab⟩ := covers_iff.mp h
  obtain ⟨c,hc,hbc⟩ := kept prune (List.mem_append_right (new k) hb)
  unfold grow
  exact covers_iff.mpr ⟨c,hc,Dom.trans hab hbc⟩

theorem grow_ne (prune : Bool) {s new : State K A} (h : closed s new ≠ true) :
    down s ≠ down (grow prune s new) := by
  intro he
  apply h
  apply closed_iff.mpr
  intro k a ha
  apply covers_iff.mp
  change down s k a = true
  rw [he]
  exact covers_iff.mpr (kept prune (List.mem_append_left (s k) ha))

variable [EnumF A]

/-- Only used in erased proofs. Each strict round loses a possible upper bound. -/
def remaining (s : State K A) := above (down s) EnumF.all

def solve [EnumF A] (prune : Bool) (expand : State K A → State K A)
    (Inv : State K A → Prop)
    (step : ∀ s, Inv s → Inv (grow prune s (expand s)))
    (s : State K A) (hs : Inv s) :
    {t : State K A // Inv t ∧ closed t (expand t) = true} :=
  let new := read [] (materialize (expand s))
  if h : closed s new then
    ⟨s, hs, by simpa [new] using h⟩
  else
    let next := read [] (materialize (grow prune s new))
    solve prune expand Inv step next (by simpa [new,next] using step s hs)
termination_by remaining s
decreasing_by
  rw [cache_eq]
  exact (above_step (grow_le prune s new) (grow_ne prune h) _).2 (EnumF.mem _)

end Subtail.FP.Max
