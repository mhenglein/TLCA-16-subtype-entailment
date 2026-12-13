import Subtail.FPTrimGraph

/-! Count the vertices and edges in the actual worklist log. -/
namespace Subtail.FP.Trim
open Recover RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D)

theorem walk_nodup {N : Type} [EnumF N] (next : N → Arcs N) (g : Log N) (todo : List N)
    (h : (g.map Prod.fst).Nodup) : ((walk next g todo).map Prod.fst).Nodup := by
  induction g,todo using walk.induct next with
  | case1 g => rw [walk]; exact h
  | case2 g v vs hn es ih =>
    rw [walk,dif_pos hn]
    exact ih (List.nodup_cons.mpr ⟨(unseen _ _).mp hn,h⟩)
  | case3 g v vs hn ih => rw [walk,dif_neg hn]; exact ih h

def classes := nodes B S (model I T B a S)

theorem unique : (classes I T B a S).Nodup :=
  walk_nodup (edges I T B a S) [] _ .nil

def keys := (classes I T B a []).map Prod.fst

theorem key_unique : (keys I T B a).Nodup := by
  unfold keys
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (unique I T B a [])
  intro u v h he
  exact h (Prod.ext he (funext fun j => Fin.elim0 j))

theorem key_present {v : Node B S} (hv : v ∈ classes I T B a S) :
    v.1 ∈ keys I T B a := by
  obtain ⟨⟨i,q,r,ht,rfl⟩,hf⟩ := (exact_nodes I T B a S v).mp hv
  exact List.mem_map.mpr ⟨_,present I T B a [] ht hf,rfl⟩

theorem concat_bound {A C : Type} (xs : List A) (f : A → List C) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (h x List.mem_cons_self)

theorem key_bound : (keys I T B a).length ≤ (B.word.length + 1) * k := by
  have h := (key_unique I T B a).length_le_of_subset
    (show keys I T B a ⊆ EnumF.all from fun v _ => EnumF.mem v)
  apply Nat.le_trans h
  change ((List.finRange (B.word.length+1)).flatMap fun i =>
    (List.finRange k).map fun q => (i,q)).length ≤ _
  apply Nat.le_trans (concat_bound _ _ k ?_)
  · simp
  · intro i _; simp

theorem inherited {i : Pos B} {q : Fin k} {r : List (Bool × Fin k)}
    (ht : Tail I B i q r) (hf : (i,q) ∈ forward I B a) :
    ∃ w ∈ roots I T B a S, ∀ j, ((vertex I T B a S i q r).2 j).2 = (w.2 j).2 := by
  induction ht with
  | last h =>
    exact ⟨vertex I T B a S _ _ [],List.mem_filter.mpr
      ⟨(stop_iff I T B a S _).mpr ⟨_,h,rfl⟩,decide_eq_true hf⟩,fun _ => rfl⟩
  | more hn h st _ ih => exact ih (descend I B a hf hn h st)

theorem last_profile {v : Node B S} (hv : v ∈ classes I T B a S) :
    ∃ w ∈ roots I T B a S, (fun j => (v.2 j).2) = (fun j => (w.2 j).2) := by
  obtain ⟨⟨i,q,r,ht,rfl⟩,hf⟩ := (exact_nodes I T B a S v).mp hv
  obtain ⟨w,hw,he⟩ := inherited I T B a S ht hf
  exact ⟨w,hw,funext he⟩

theorem terminal {v : Node B S} (hv : v ∈ classes I T B a S)
    (he : v.1.1.val = B.word.length) : v ∈ roots I T B a S := by
  obtain ⟨⟨i,q,r,ht,rfl⟩,hf⟩ := (exact_nodes I T B a S v).mp hv
  cases ht with
  | last h =>
    exact List.mem_filter.mpr ⟨(stop_iff I T B a S _).mpr ⟨_,h,rfl⟩,decide_eq_true hf⟩
  | more hn => exact False.elim (hn he)

theorem seed_bound : (roots I T B a S).length ≤ k := by
  apply Nat.le_trans (List.length_filter_le _ _)
  unfold stops
  apply Nat.le_trans (concat_bound _ _ 1 ?_)
  · rw [Nat.mul_one]; exact Nat.le_of_eq List.length_finRange
  · intro q _
    split <;> simp

theorem move_bound (v : Key B) : (moves I B v).length ≤ 2 * (B.word.length+1) := by
  unfold moves
  apply concat_bound _ _ (B.word.length+1)
  intro b _
  apply Nat.le_trans (concat_bound _ _ (B.word.length+1) ?_)
  · cases step I v.2 b <;> simp
  · intro q _
    apply Nat.le_trans (concat_bound _ _ 1 ?_)
    · rw [Nat.mul_one]; exact Nat.le_of_eq List.length_finRange
    · intro i _
      split <;> simp

def edgeCount := ((model I T B a S).2.flatMap Prod.snd).length

theorem edge_bound : edgeCount I T B a S ≤ (classes I T B a S).length * (2 * (B.word.length+1)) := by
  unfold classes nodes
  rw [List.length_map]
  apply concat_bound
  intro e he
  rw [(recorded I T B a S e he).2]
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [arcs,List.length_map]
  exact move_bound I B _

end Subtail.FP.Trim
