import Subtail.FPPosetCompare

/-! Exact recognition of the local substitution relation leaves a
cover of mutually incomparable stops. -/
namespace Subtail.FP.Poset
open Live RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool)

theorem compatible_iff (q p : Fin k) : compatible I q p = true ↔ Sim I q p := by
  refine ⟨compatible_sound I,fun h => List.all_eq_true.mpr ?_⟩
  intro b _
  cases e : step I q b with
  | none => rfl
  | some j => simp [h b j e]

abbrev Dominated (q p : Fin k) :=
  Sim I q p ∧ stop I T B a q ⊑ stop I T B a p

variable (plan : Overlap.Plan D)

def matchesAt (fast : Guide D) (idx : Thunk (Index I T B a)) (q p : Fin k) :=
  compatible I q p && compareAt I T B a fast idx q p

theorem matches_iff (q p : Fin k) :
    matchesAt I T B a (guide I T B a plan) (index I T B a) q p = true ↔
      Dominated I T B a q p := by
  simp only [matchesAt,Bool.and_eq_true,compatible_iff,compare_iff,Dominated]

variable (qs : List (Fin k))

def select :=
  let fast := guide I T B a plan
  let idx := index I T B a
  prune (matchesAt I T B a fast idx) qs

theorem select_sub : select I T B a plan qs ⊆ qs := prune_sub _ _

theorem select_cover {q} (hq : q ∈ qs) :
    ∃ p ∈ select I T B a plan qs, Dominated I T B a q p :=
  prune_cover _ (Dominated I T B a) (fun _ => ⟨fun _ _ h => h,Dom.refl _⟩)
    (fun h g => ⟨fun b j st => g.1 b j (h.1 b j st),Dom.trans h.2 g.2⟩)
    (fun u v => (matches_iff I T B a plan u v).mp) qs hq

private theorem incomparable {A : Type} (cmp : A → A → Bool) (xs : List A) :
    (prune cmp xs).Pairwise (fun x y => cmp x y ≠ true ∧ cmp y x ≠ true) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [prune]
    split
    · exact ih
    · rename_i keep
      refine List.pairwise_cons.mpr ⟨?_,List.Pairwise.filter _ ih⟩
      intro y hy
      obtain ⟨mem,h⟩ := List.mem_filter.mp hy
      exact ⟨fun yes => keep (List.any_eq_true.mpr ⟨y,mem,yes⟩),by simpa using h⟩

theorem antichain :
    (select I T B a plan qs).Pairwise (fun q p =>
      ¬ Dominated I T B a q p ∧ ¬ Dominated I T B a p q) := by
  simp only [select,← matches_iff I T B a plan]
  exact incomparable _ _

/-- Every retained stop is maximal even among the original stops. -/
theorem maximal {q p} (hq : q ∈ select I T B a plan qs) (hp : p ∈ qs)
    (h : Dominated I T B a q p) : Dominated I T B a p q := by
  obtain ⟨u,hu,g⟩ := select_cover I T B a plan qs hp
  by_cases e : q = u
  · exact e.symm ▸ g
  have both : Dominated I T B a q u :=
    ⟨fun b j st => g.1 b j (h.1 b j st),Dom.trans h.2 g.2⟩
  let R := fun v w => v = w ∨ ¬ Dominated I T B a v w
  have no := antichain I T B a plan qs
  have lr : (select I T B a plan qs).Pairwise R := no.imp (fun h => Or.inr h.1)
  have rl : (select I T B a plan qs).Pairwise (flip R) := no.imp (fun h => Or.inr h.2)
  have rel := List.Pairwise.forall_of_forall_of_flip (R := R) (fun _ _ => Or.inl rfl) lr rl hq hu
  exact False.elim ((rel.resolve_left e) both)

end Subtail.FP.Poset
