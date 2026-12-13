import Subtail.FPTrimEval

/-! Permanently remove a stop only when a retained stop preserves every
successful step and dominates it at all possible cut inputs. -/
namespace Subtail.FP.Live
open Recover Sparse RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool)

abbrev Cap (A : Type) [Dom A] := Option {h : A // ∀ x : A, x ⊑ h}

def Sim (q p : Fin k) := ∀ (b : Bool) (j : Fin k), step I q b = some j → step I p b = some j

def compatible (q p : Fin k) := EnumF.all.all fun b =>
  match step I q b with
  | none => true
  | some j => step I p b == some j

theorem compatible_sound {q p : Fin k} (h : compatible I q p = true) : Sim I q p := by
  intro b j st
  have ok := List.all_eq_true.mp h b (EnumF.mem _)
  simpa [st] using ok

def stop (q : Fin k) := pair I T B a (endpoint B) q []

theorem increasing (q : Fin k) : Mono (stop I T B a q).1 := by
  intro x y h
  have hr := row_mono (prefixGraph I B) (endpoint B)
    (base_increasing T a (prefixGraph I B) h)
  apply T.mono
  intro l
  cases l with
  | F => exact old_mono T a h _ hr
  | S => exact Dom.refl _
  | K b => simp only [lastRow]; split <;> first | exact h | exact hr _

section Selection
variable {A : Type} (cmp : A → A → Bool)

def prune : List A → List A
  | [] => []
  | x :: xs =>
    let ys := prune xs
    if ys.any (cmp x) then ys else x :: ys.filter fun y => !cmp y x

theorem prune_sub (xs : List A) : prune cmp xs ⊆ xs := by
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro y hy
    simp only [prune] at hy
    split at hy
    · exact List.mem_cons_of_mem _ (ih hy)
    · exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right fun h => ih (List.mem_filter.mp h).1)

theorem prune_cover (R : A → A → Prop) (refl : ∀ x, R x x)
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (sound : ∀ x y, cmp x y = true → R x y)
    (xs : List A) {x : A} (hx : x ∈ xs) : ∃ y ∈ prune cmp xs, R x y := by
  induction xs with
  | nil => cases hx
  | cons z xs ih =>
    simp only [prune]
    split
    · rename_i hd
      rcases List.mem_cons.mp hx with rfl | hm
      · obtain ⟨p,hp,le⟩ := List.any_eq_true.mp hd
        exact ⟨p,hp,sound _ _ le⟩
      · exact ih hm
    · rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨_,List.mem_cons_self,refl _⟩
      obtain ⟨p,hp,le⟩ := ih hm
      by_cases h : cmp p z = true
      · exact ⟨z,List.mem_cons_self,trans le (sound _ _ h)⟩
      · exact ⟨p,List.mem_cons_of_mem z (List.mem_filter.mpr ⟨hp,by simp [h]⟩),le⟩

end Selection

def probe (x : D) (data : List D) (q : Fin k) :=
  (last I T B a [x] (fun _ => Recover.readCut B data) (endpoint B) q 0).1

theorem probe_eq (x : D) (q : Fin k) :
    probe I T B a x (Max.oldSolution I T B (a,x)) q = (stop I T B a q).1 x := by
  unfold probe
  rw [Recover.readCut_eq]
  rfl

/-- Materialize both old cuts before partially applying the comparison. -/
def select (cap : Cap D) (qs : List (Fin k)) : List (Fin k) :=
  match cap with
  | none => qs
  | some h =>
    if qs.length ≤ 1 then qs else
    let low := Max.oldSolution I T B (a,Dom.bot)
    let high := Max.oldSolution I T B (a,h.val)
    prune (fun q p => compatible I q p &&
      decide (probe I T B a h.val high q ⊑ probe I T B a Dom.bot low p)) qs

theorem select_sub (cap : Cap D) (qs : List (Fin k)) :
    select I T B a cap qs ⊆ qs := by
  cases cap with
  | none => exact fun _ h => h
  | some h => simp only [select]; split <;> first | exact prune_sub _ _ | exact fun _ h => h

theorem select_cover (cap : Cap D) (qs : List (Fin k)) {q} (hq : q ∈ qs) :
    ∃ p ∈ select I T B a cap qs, Sim I q p ∧ stop I T B a q ⊑ stop I T B a p := by
  let R := fun q p => Sim I q p ∧ stop I T B a q ⊑ stop I T B a p
  have refl : ∀ q, R q q := fun _ => ⟨fun _ _ h => h,Dom.refl _⟩
  cases cap with
  | none => exact ⟨q,hq,refl q⟩
  | some top =>
    simp only [select]
    split
    · exact ⟨q,hq,refl q⟩
    refine prune_cover _ R refl (fun h g =>
      ⟨fun b j st => g.1 b j (h.1 b j st), Dom.trans h.2 g.2⟩) ?_ qs hq
    intro u v h
    simp only [Bool.and_eq_true,decide_eq_true_eq,probe_eq] at h
    have le : ∀ x, (stop I T B a u).1 x ⊑ (stop I T B a v).1 x := fun x =>
      Dom.trans (increasing I T B a u (top.property x))
        (Dom.trans h.2 (increasing I T B a v (Dom.low x)))
    exact ⟨compatible_sound I h.1,le,le⟩

end Subtail.FP.Live
