import Subtail.FPOverlapProbe

/-! Bind cut solutions once per demanded bound. Keep the transition
test outside the shared tree so incompatible stops need no probes. -/
namespace Subtail.FP.Overlap
open Live RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool)

/-- Delay the concrete solution vector, so probing another stop
cannot rerun the old fixed-point calculation. -/
def cut (x : D) : Thunk (List D) :=
  Thunk.mk fun _ => Max.oldSolution I T B (a,x)

theorem cut_eq (q : Fin k) :
    (fun x => probe I T B a x (cut I T B a x).get q) = (stop I T B a q).1 :=
  funext fun x => probe_eq I T B a x q

def compareAt (s : Scheme D) : Tree D (List D) :=
  let row := cut I T B a
  prepare s row s.depth Dom.bot s.top (row Dom.bot) (row s.top)

theorem compare_eq (s : Scheme D) (q p : Fin k) :
    test (probe I T B a) s.depth (compareAt I T B a s) q p =
      verify s (stop I T B a q).1 (stop I T B a p).1 s.depth Dom.bot s.top := by
  simp only [compareAt,prepare_eq,cut_eq]

variable (plan : Plan D) (qs : List (Fin k))

def select :=
  match plan with
  | none => qs
  | some s =>
    if qs.length ≤ 1 then qs else
    let tree := compareAt I T B a s
    prune (fun q p => compatible I q p && test (probe I T B a) s.depth tree q p) qs

theorem select_sub : select I T B a plan qs ⊆ qs := by
  cases plan with
  | none => exact fun _ h => h
  | some s => simp only [select]; split <;> first | exact prune_sub _ _ | exact fun _ h => h

theorem select_cover {q} (hq : q ∈ qs) :
    ∃ p ∈ select I T B a plan qs, Sim I q p ∧ stop I T B a q ⊑ stop I T B a p := by
  let R := fun q p => Sim I q p ∧ stop I T B a q ⊑ stop I T B a p
  have refl : ∀ q, R q q := fun _ => ⟨fun _ _ h => h,Dom.refl _⟩
  cases plan with
  | none => exact ⟨q,hq,refl q⟩
  | some s =>
    simp only [select]
    split
    · exact ⟨q,hq,refl q⟩
    refine prune_cover _ R refl (fun h g =>
      ⟨fun b j st => g.1 b j (h.1 b j st),Dom.trans h.2 g.2⟩) ?_ qs hq
    intro u v h
    simp only [Bool.and_eq_true,compare_eq] at h
    have le : ∀ x, (stop I T B a u).1 x ⊑ (stop I T B a v).1 x := fun x =>
      sound s (increasing I T B a u) (increasing I T B a v) _ _ _ h.2 x
        (Dom.low x) (s.greatest x)
    exact ⟨compatible_sound I h.1,le,le⟩

end Subtail.FP.Overlap
