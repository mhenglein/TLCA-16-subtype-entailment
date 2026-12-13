import Subtail.FPLiveGraph
import Subtail.FPTrimEnds

/-! A lower bound on the number of saved vertices. Count distinct
terminal keys separately from the remaining interior vertices. -/
namespace Subtail.FP.Live
open Recover Sparse RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool)
variable (Q : List (Fin k)) (S : List D) (sub : Q ⊆ stopsAt I B a)

include sub in
theorem stopped {v : Node B S} (hv : v ∈ nodes B S (model I T B a Q S))
    (he : v.1.1.val = B.word.length) : v ∈ roots I T B a Q S := by
  obtain ⟨i,q,r,ht,_,hq,rfl⟩ := (exact_nodes I T B a Q S sub v).mp hv
  cases ht with
  | last => exact List.mem_map.mpr ⟨_,hq,rfl⟩
  | more hn => exact False.elim (hn he)

include sub in
theorem savings :
    (model I T B a Q S).2.length + (stopsAt I B a).length ≤
    (Trim.model I T B a S).2.length + Q.length := by
  let xs := nodes B S (model I T B a Q S)
  let ys := nodes B S (Trim.model I T B a S)
  let f := fun v : Node B S => Trim.interior B v.1
  have hn : xs.Nodup := Trim.walk_nodup (Trim.edges I T B a S) [] _ .nil
  have mid : (xs.filter f).length ≤ (ys.filter f).length := by
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ hn)
    intro v hv
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hv
    exact List.mem_filter.mpr ⟨subset I T B a Q S sub hm,hf⟩
  have ends : (xs.filter fun v => !f v).length ≤ (roots I T B a Q S).length := by
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ hn)
    intro v hv
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hv
    exact stopped I T B a Q S sub hm (by simpa [f,Trim.interior] using hf)
  rw [roots,List.length_map] at ends
  have old : (stopsAt I B a).length ≤
      ((ys.filter fun v => !f v).map fun v => v.1.2).length := by
    apply List.Nodup.length_le_of_subset
      (List.Pairwise.filter _ (List.nodup_finRange k))
    intro q hq
    obtain ⟨hc,hf⟩ := (mem_stopsAt I B a q).mp hq
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨Trim.present I T B a S (.last hc) hf,by simp [f,Trim.interior,vertex,endpoint]⟩,rfl⟩
  rw [List.length_map] at old
  have cutX := Trim.partition_length xs f
  have cutY := Trim.partition_length ys f
  have lenX : xs.length = (model I T B a Q S).2.length := List.length_map _
  have lenY : ys.length = (Trim.model I T B a S).2.length := List.length_map _
  omega

end Subtail.FP.Live
