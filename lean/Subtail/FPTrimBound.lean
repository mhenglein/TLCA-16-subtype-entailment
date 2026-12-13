import Subtail.FPTrimCount
import Subtail.FPTrimEnds
import Subtail.FPTrimEval

/-! First-response vectors can be arbitrary. Last-response vectors must
come from a retained seed. Count deterministic stops separately. -/
namespace Subtail.FP.Trim
open Recover Sparse RankQuery
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D)

def profiles := (EnumF.all (D := D)).length ^ S.length

private theorem profile_length :
    (EnumF.all (D := Ix S → D)).length = profiles S := by
  change (tables (E := D) (List.finRange S.length)).length = _
  rw [tables_length,List.length_finRange]
  rfl

theorem group_bound (vs : List (Node B S)) (ks : List (Key B)) (hn : vs.Nodup)
    (sub : vs ⊆ classes I T B a S) (hk : ∀ v ∈ vs, v.1 ∈ ks) :
    vs.length ≤ ks.length * profiles S * min (roots I T B a S).length (profiles S) := by
  let first := fun v : Node B S => fun j => (v.2 j).1
  let last := fun v : Node B S => fun j => (v.2 j).2
  have hi : Function.Injective (fun v : Node B S => (v.1,first v,last v)) := by
    intro u v he
    obtain ⟨h,eq⟩ := Prod.mk.inj he
    exact Prod.ext h (funext fun j => Prod.ext
      (congrFun (Prod.mk.inj eq).1 j) (congrFun (Prod.mk.inj eq).2 j))
  have count (rs : List (Ix S → D)) (hr : ∀ v ∈ vs, last v ∈ rs) :
      vs.length ≤ ks.length * profiles S * rs.length := by
    rw [← profile_length]
    exact length_le_key_profile_root hn Prod.fst first last hk
      (fun _ _ => EnumF.mem _) hr hi
  by_cases le : (roots I T B a S).length ≤ profiles S
  · rw [Nat.min_eq_left le]
    have h := count ((roots I T B a S).map last) (by
      intro v hv
      obtain ⟨w,hw,he⟩ := last_profile I T B a S (sub hv)
      exact List.mem_map.mpr ⟨w,hw,he.symm⟩)
    rwa [List.length_map] at h
  · rw [Nat.min_eq_right (Nat.le_of_not_le le)]
    have h := count EnumF.all (fun _ _ => EnumF.mem _)
    rwa [profile_length] at h

theorem vertex_bound :
    (classes I T B a S).length ≤ (keys I T B a).length * profiles S *
      min (roots I T B a S).length (profiles S) :=
  group_bound I T B a S _ _ (unique I T B a S) (fun _ h => h)
    (fun _ h => key_present I T B a S h)

theorem sharp_bound :
    (classes I T B a S).length ≤ (roots I T B a S).length +
      ((keys I T B a).length - (roots I T B a S).length) * profiles S *
        min (roots I T B a S).length (profiles S) := by
  let vs := classes I T B a S
  let p := fun v : Node B S => interior B v.1
  have nd := unique I T B a S
  have h := group_bound I T B a S (vs.filter p) (middle I T B a)
    (List.Pairwise.filter _ nd) (fun _ h => (List.mem_filter.mp h).1)
    (fun _ h => List.mem_filter.mpr ⟨key_present I T B a S (List.mem_filter.mp h).1,
      (List.mem_filter.mp h).2⟩)
  have ends : (vs.filter fun v => !p v).length ≤ (roots I T B a S).length := by
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ nd)
    intro v hv
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hv
    exact terminal I T B a S h1 (by simpa [p,interior] using h2)
  change vs.length ≤ _
  rw [← partition_length vs p,Nat.add_comm]
  exact Nat.add_le_add ends (Nat.le_trans h (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (middle_bound I T B a S))))

theorem cache_bound (c : Cache I T B a S) :
    let e := c.val.1.length
    let u := (keys I T B a).length
    let P := profiles S
    let V := c.val.2.length
    V ≤ e + (u-e)*P*min e P ∧ e ≤ k ∧ u ≤ (B.word.length+1)*k ∧
      (c.val.2.flatMap Prod.snd).length ≤ V * (2*(B.word.length+1)) := by
  rw [c.property]
  have v := sharp_bound I T B a S
  have edges := edge_bound I T B a S
  simp only [classes,nodes,List.length_map] at v edges
  exact ⟨v,seed_bound I T B a S,key_bound I T B a,edges⟩

end Subtail.FP.Trim
