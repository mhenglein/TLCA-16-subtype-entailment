import Subtail.FPTrimSize

/-! Separate the deterministic stop vertices from interior classes. -/
namespace Subtail.FP.Trim
open Recover RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D)

def interior (v : Key B) := decide (v.1.val ≠ B.word.length)
def middle := (keys I T B a).filter (interior B)

theorem partition_length {A : Type} (l : List A) (f : A → Bool) :
    (l.filter f).length + (l.filter fun v => !f v).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h] <;> omega

private theorem distinct {A C : Type} (l : List A) (keep : A → Bool)
    (f : A → C) (g : C → A) (inv : ∀ v, g (f v) = v) (h : l.Nodup) :
    (l.flatMap fun v => if keep v then [f v] else []).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    split
    · apply List.nodup_cons.mpr
      refine ⟨?_,ih ht⟩
      intro h
      obtain ⟨v,hv,e⟩ := List.mem_flatMap.mp h
      split at e
      · have eq := congrArg g (List.mem_singleton.mp e)
        rw [inv,inv] at eq
        exact hn (eq.symm ▸ hv)
      · cases e
    · exact ih ht

theorem root_unique : (roots I T B a S).Nodup := by
  apply List.Pairwise.filter
  apply distinct (List.finRange k) _ _ (fun v : Node B S => v.1.2)
  · intro v; rfl
  · exact List.nodup_finRange _

theorem root_key_unique : ((roots I T B a S).map Prod.fst).Nodup := by
  apply List.pairwise_map.mpr
  -- Distinct stops have distinct keys, since the stop table is determined.
  suffices h : ∀ xs : List (Node B S), xs ⊆ roots I T B a S → xs.Nodup →
      xs.Pairwise (fun u v => u.1 ≠ v.1) from h _ (fun _ m => m) (root_unique I T B a S)
  intro xs
  induction xs with
  | nil => exact fun _ _ => .nil
  | cons u xs ih =>
    intro sub nd
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    refine List.pairwise_cons.mpr ⟨?_,ih (fun _ m => sub (List.mem_cons_of_mem _ m)) ht⟩
    intro v hv he
    have hu := sub (List.mem_cons_self (a := u))
    have hw := sub (List.mem_cons_of_mem u hv)
    obtain ⟨q,_,rfl⟩ := (stop_iff I T B a S _).mp (List.mem_filter.mp hu).1
    obtain ⟨p,_,rfl⟩ := (stop_iff I T B a S _).mp (List.mem_filter.mp hw).1
    have eq : q = p := congrArg Prod.snd he
    subst p
    exact hn hv

theorem root_key (v : Node B S) (h : v ∈ roots I T B a S) :
    v.1 ∈ keys I T B a ∧ (!interior B v.1) = true := by
  have hv := seed_live I T B a S v h
  refine ⟨key_present I T B a S ((exact_nodes I T B a S v).mpr hv),?_⟩
  obtain ⟨q,_,rfl⟩ := (stop_iff I T B a S _).mp (List.mem_filter.mp h).1
  simp [interior,vertex,endpoint]

theorem middle_bound :
    (middle I T B a).length ≤ (keys I T B a).length - (roots I T B a S).length := by
  have h := (root_key_unique I T B a S).length_le_of_subset
    (l₂ := (keys I T B a).filter fun v => !interior B v) (by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      exact List.mem_filter.mpr (root_key I T B a S v hv))
  rw [List.length_map] at h
  have part := partition_length (keys I T B a) (interior B)
  unfold middle
  omega

end Subtail.FP.Trim
