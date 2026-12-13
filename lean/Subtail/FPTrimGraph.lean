import Subtail.FPTrimKeys
import Subtail.FPRecoverStep

/-! Keep exactly the legal suffixes whose keys can be reached from a
first emission. Refinement preserves the trimmed graph without another
forward search. -/
namespace Subtail.FP.Trim
open Recover Sparse RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D)

def roots := (stops I T B a S).filter fun v => decide (v.1 ∈ forward I B a)
def edges (v : Node B S) :=
  (arcs I T B a S v).filter fun e => decide (e.2.1 ∈ forward I B a)

def model : Graph B S :=
  let rs := roots I T B a S
  (rs,walk (edges I T B a S) [] rs)

def Live (v : Node B S) := Real I T B a S v ∧ v.1 ∈ forward I B a

theorem seed_live (v : Node B S) (h : v ∈ roots I T B a S) : Live I T B a S v := by
  obtain ⟨h,hf⟩ := List.mem_filter.mp h
  obtain ⟨q,hc,rfl⟩ := (stop_iff I T B a S _).mp h
  exact ⟨⟨_,_,_,.last hc,rfl⟩,of_decide_eq_true hf⟩

theorem edge_live (v : Node B S) (hv : Live I T B a S v)
    (e : Bool × Node B S) (he : e ∈ edges I T B a S v) : Live I T B a S e.2 := by
  obtain ⟨h,hf⟩ := List.mem_filter.mp he
  exact ⟨arc_real I T B a S v hv.1 e h,of_decide_eq_true hf⟩

theorem recorded : Generated (edges I T B a S) (Live I T B a S) (model I T B a S).2 :=
  walk_sound _ _ (edge_live I T B a S) [] _ (by intro e h; cases h) (seed_live I T B a S)

theorem present {i : Pos B} {q : Fin k} {r : List (Bool × Fin k)}
    (ht : Tail I B i q r) (hf : (i,q) ∈ forward I B a) :
    vertex I T B a S i q r ∈ nodes B S (model I T B a S) := by
  have hc := walk_closed (edges I T B a S) [] (roots I T B a S)
  induction ht with
  | last h =>
    exact hc.1 _ (List.mem_filter.mpr
      ⟨(stop_iff I T B a S _).mpr ⟨_,h,rfl⟩,decide_eq_true hf⟩)
  | @more i q p b r hn h st _ ih =>
    have hm := (moves_iff I B (adv B i b,p) b i q).mpr ⟨st,hn,h,rfl⟩
    exact hc.2.2 _ (ih (descend I B a hf hn h st)) (by simp)
      (b,vertex I T B a S i q ((b,p)::r))
      (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(b,i,q),hm,rfl⟩,decide_eq_true hf⟩)

theorem exact_nodes (v : Node B S) :
    v ∈ nodes B S (model I T B a S) ↔ Live I T B a S v := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact (recorded I T B a S e he).1
  · rintro ⟨⟨i,q,r,ht,rfl⟩,hf⟩
    exact present I T B a S ht hf

variable (x : D)

theorem roots_extend :
    (roots I T B a S).map (extendStop I T B a S x (Recover.cut I T B a x)) =
      roots I T B a (x::S) := by
  unfold roots
  rw [← stops_extend,List.filter_map]
  rfl

theorem edges_extend (v : Node B (x::S)) (hv : Live I T B a (x::S) v) :
    edges I T B a (x::S) v =
      extend I T B a S x (model I T B a S) (Recover.cut I T B a x) v := by
  have hit : Recover.project B S x v ∈ nodes B S (model I T B a S) := by
    obtain ⟨⟨i,q,r,ht,rfl⟩,hf⟩ := hv
    exact present I T B a S ht hf
  unfold Recover.extend
  rw [read_generated _ (recorded I T B a S) _ hit]
  simp only [Option.getD_some,edges,arcs,List.filter_map,List.map_map]
  apply congrArg (fun f => ((moves I B v.1).filter fun e =>
    decide (e.2 ∈ forward I B a)).map f)
  funext e
  obtain ⟨b,i,q⟩ := e
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  cases j using Fin.cases <;> rfl

theorem refine_eq :
    refineGraph I T B a S x (model I T B a S) = model I T B a (x::S) := by
  unfold refineGraph
  dsimp only
  rw [Recover.readCut_eq]
  change ((roots I T B a S).map _,walk _ [] ((roots I T B a S).map _)) = _
  rw [roots_extend]
  refine Prod.ext rfl ?_
  symm
  exact walk_congr _ _ _ (edge_live I T B a (x::S)) (edges_extend I T B a S x)
    [] _ (seed_live I T B a (x::S))

end Subtail.FP.Trim
