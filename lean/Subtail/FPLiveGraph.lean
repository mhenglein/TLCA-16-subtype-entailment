import Subtail.FPTrimEval

/-! A graph generated from a fixed subset of the reachable stops.
Only its seeds change. Every retained vertex still has all its old
labelled outgoing edges, so a restart can reuse the old update. -/
namespace Subtail.FP.Live
open Recover Sparse RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool)

def candidates (f : List (Key B)) :=
  (List.finRange k).filter fun q =>
    clear I (oldColour I B (endpoint B)) q && decide ((endpoint B,q) ∈ f)

abbrev stopsAt := candidates I B (Trim.forward I B a)

theorem mem_stopsAt (q : Fin k) :
    q ∈ stopsAt I B a ↔ clear I (oldColour I B (endpoint B)) q = true ∧
      (endpoint B,q) ∈ Trim.forward I B a := by
  simp [stopsAt,candidates]

def terminal : Fin k → List (Bool × Fin k) → Fin k
  | q, [] => q
  | _, (_,p)::r => terminal p r

variable (Q : List (Fin k)) (S : List D)

def roots := Q.map fun q => vertex I T B a S (endpoint B) q []

def model : Graph B S :=
  let rs := roots I T B a Q S
  (rs,walk (Trim.edges I T B a S) [] rs)

def Survives (v : Node B S) : Prop :=
  ∃ i q r, Tail I B i q r ∧ (i,q) ∈ Trim.forward I B a ∧ terminal q r ∈ Q ∧
    vertex I T B a S i q r = v

theorem edge (v : Node B S) (hv : Survives I T B a Q S v)
    (e : Bool × Node B S) (he : e ∈ Trim.edges I T B a S v) :
    Survives I T B a Q S e.2 := by
  obtain ⟨j,p,r,ht,_,hq,rfl⟩ := hv
  obtain ⟨he,hf⟩ := List.mem_filter.mp he
  obtain ⟨⟨b,i,q⟩,hm,rfl⟩ := List.mem_map.mp he
  obtain ⟨hs,hn,hc,ha⟩ := (moves_iff I B (j,p) b i q).mp hm
  change adv B i b = j at ha
  subst j
  exact ⟨i,q,(b,p)::r,.more hn hc hs ht,of_decide_eq_true hf,hq,rfl⟩

theorem present {i : Pos B} {q : Fin k} {r : List (Bool × Fin k)}
    (ht : Tail I B i q r) (hf : (i,q) ∈ Trim.forward I B a) (hq : terminal q r ∈ Q) :
    vertex I T B a S i q r ∈ nodes B S (model I T B a Q S) := by
  have hc := walk_closed (Trim.edges I T B a S) [] (roots I T B a Q S)
  induction ht with
  | last => exact hc.1 _ (List.mem_map.mpr ⟨_,hq,rfl⟩)
  | @more i q p b r hn h st _ ih =>
    have hm := (moves_iff I B (adv B i b,p) b i q).mpr ⟨st,hn,h,rfl⟩
    exact hc.2.2 _ (ih (Trim.descend I B a hf hn h st) hq) (by simp)
      (b,vertex I T B a S i q ((b,p)::r))
      (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(b,i,q),hm,rfl⟩,decide_eq_true hf⟩)

variable (sub : Q ⊆ stopsAt I B a)
include sub

theorem seed (v : Node B S) (hv : v ∈ roots I T B a Q S) : Survives I T B a Q S v := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hc,hf⟩ := (mem_stopsAt I B a q).mp (sub hq)
  exact ⟨_,_,_,.last hc,hf,hq,rfl⟩

theorem recorded :
    Generated (Trim.edges I T B a S) (Survives I T B a Q S) (model I T B a Q S).2 :=
  walk_sound _ _ (edge I T B a Q S) [] _ (by intro e h; cases h) (seed I T B a Q S sub)

theorem exact_nodes (v : Node B S) :
    v ∈ nodes B S (model I T B a Q S) ↔ Survives I T B a Q S v := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact (recorded I T B a Q S sub e he).1
  · rintro ⟨i,q,r,ht,hf,hq,rfl⟩
    exact present I T B a Q S ht hf hq

theorem subset : nodes B S (model I T B a Q S) ⊆ nodes B S (Trim.model I T B a S) := by
  intro v hv
  obtain ⟨i,q,r,ht,hf,_,rfl⟩ := (exact_nodes I T B a Q S sub v).mp hv
  exact Trim.present I T B a S ht hf

/-- No later refinement of an absent class can be reached, even via a
different legal suffix that once gave the same sampled responses. -/
theorem absent_forever (i : Pos B) (q : Fin k) (r : List (Bool × Fin k))
    (missing : vertex I T B a S i q r ∉ nodes B S (model I T B a Q S)) (xs : List D) :
    vertex I T B a (xs ++ S) i q r ∉ nodes B (xs ++ S) (model I T B a Q (xs ++ S)) := by
  induction xs with
  | nil => exact missing
  | cons x xs ih =>
    intro hv
    obtain ⟨j,p,s,ht,hf,hq,eq⟩ :=
      (exact_nodes I T B a Q (x :: (xs ++ S)) sub _).mp hv
    have proj : vertex I T B a (xs ++ S) j p s = vertex I T B a (xs ++ S) i q r :=
      congrArg (Recover.project B (xs ++ S) x) eq
    exact ih (proj ▸ present I T B a Q _ ht hf hq)

theorem refine_eq (x : D) :
    refineGraph I T B a S x (model I T B a Q S) = model I T B a Q (x::S) := by
  have hs : (roots I T B a Q S).map (extendStop I T B a S x (Recover.cut I T B a x)) =
      roots I T B a Q (x::S) := by
    unfold roots
    rw [List.map_map]
    apply congrArg (fun f => Q.map f)
    funext q
    refine Prod.ext rfl ?_
    funext j
    cases j using Fin.cases <;> rfl
  unfold refineGraph
  dsimp only
  rw [readCut_eq]
  change ((roots I T B a Q S).map _,walk _ [] ((roots I T B a Q S).map _)) = _
  rw [hs]
  refine Prod.ext rfl ?_
  symm
  refine walk_congr _ _ _ (edge I T B a Q (x::S)) ?_ [] _ (seed I T B a Q (x::S) sub)
  rintro v ⟨i,q,r,ht,hf,hq,rfl⟩
  have hit : Recover.project B S x (vertex I T B a (x::S) i q r) ∈
      nodes B S (model I T B a Q S) := present I T B a Q S ht hf hq
  unfold Recover.extend
  rw [read_generated _ (recorded I T B a Q S sub) _ hit]
  simp only [Option.getD_some,Trim.edges,arcs,List.filter_map,List.map_map]
  apply congrArg (fun f => ((moves I B (i,q)).filter fun e =>
    decide (e.2 ∈ Trim.forward I B a)).map f)
  funext e
  obtain ⟨b,j,p⟩ := e
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext t
  cases t using Fin.cases <;> rfl

end Subtail.FP.Live
