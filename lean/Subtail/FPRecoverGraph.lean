import Subtail.FPRecoverWalk

/-! Exact suffix classes, including those hidden by maximality. Edges
point from a child suffix to each possible one-letter extension on the left. -/
namespace Subtail.FP.Recover
open Sparse RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D)

abbrev Key := Pos B × Fin k
abbrev Node := Key B × Table S

def moves (c : Key B) : List (Bool × Key B) :=
  EnumF.all.flatMap fun b => (step I c.2 b).toList.flatMap fun q =>
    EnumF.all.flatMap fun i =>
      if i.val ≠ B.word.length ∧ clear I (oldColour I B i) q = true ∧ adv B i b = c.1
      then [(b,i,q)] else []

theorem moves_iff (c : Key B) (b : Bool) (i : Pos B) (q : Fin k) :
    (b,i,q) ∈ moves I B c ↔ step I c.2 b = some q ∧ i.val ≠ B.word.length ∧
      clear I (oldColour I B i) q = true ∧ adv B i b = c.1 := by
  unfold moves
  constructor
  · intro h
    obtain ⟨d,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    split at h
    · rename_i ok
      cases List.mem_singleton.mp h
      exact ⟨by simpa using hu,ok⟩
    · cases h
  · rintro ⟨hs,h⟩
    exact List.mem_flatMap.mpr ⟨b,EnumF.mem _,List.mem_flatMap.mpr
      ⟨q,by simp [hs],List.mem_flatMap.mpr ⟨i,EnumF.mem _,by simp [h]⟩⟩⟩

def stops : List (Node B S) :=
  EnumF.all.flatMap fun q =>
    if clear I (oldColour I B (endpoint B)) q then
      [((endpoint B,q),last I T B a S (cuts I T B a S) (endpoint B) q)] else []

def arcs (v : Node B S) : Arcs (Node B S) :=
  (moves I B v.1).map fun (b,i,q) =>
    (b,(i,q),more I T B a S (cuts I T B a S) i q b v.2)

def vertex (i : Pos B) (q : Fin k) (r : List (Bool × Fin k)) : Node B S :=
  ((i,q),restrict S (pair I T B a i q r))

def Real (v : Node B S) := ∃ i q r, Tail I B i q r ∧ vertex I T B a S i q r = v

theorem stop_iff (v : Node B S) :
    v ∈ stops I T B a S ↔ ∃ q, clear I (oldColour I B (endpoint B)) q = true ∧
      vertex I T B a S (endpoint B) q [] = v := by
  simp [stops, EnumF.all, EnumF.mem, eq_comm (a := v)]
  rfl

theorem arc_real (v : Node B S) (hv : Real I T B a S v)
    (e : Bool × Node B S) (he : e ∈ arcs I T B a S v) : Real I T B a S e.2 := by
  obtain ⟨j,p,r,ht,rfl⟩ := hv
  obtain ⟨⟨b,i,q⟩,hm,rfl⟩ := List.mem_map.mp he
  obtain ⟨hs,hn,hc,ha⟩ := (moves_iff I B (j,p) b i q).mp hm
  change adv B i b = j at ha
  subst j
  exact ⟨i,q,(b,p)::r,.more hn hc hs ht,rfl⟩

abbrev Graph := List (Node B S) × Log (Node B S)
def model : Graph B S :=
  let roots := stops I T B a S
  (roots,walk (arcs I T B a S) [] roots)

def nodes (g : Graph B S) := g.2.map Prod.fst

theorem recorded : Generated (arcs I T B a S) (Real I T B a S) (model I T B a S).2 := by
  apply walk_sound _ _ (arc_real I T B a S) _ _ (by intro e h; cases h)
  intro v hv
  obtain ⟨q,hc,rfl⟩ := (stop_iff I T B a S v).mp hv
  exact ⟨_,_,_,.last hc,rfl⟩

theorem present {i : Pos B} {q : Fin k} {r : List (Bool × Fin k)} (ht : Tail I B i q r) :
    vertex I T B a S i q r ∈ nodes B S (model I T B a S) := by
  have hc := walk_closed (arcs I T B a S) [] (stops I T B a S)
  induction ht with
  | last h => exact hc.1 _ ((stop_iff I T B a S _).mpr ⟨_,h,rfl⟩)
  | @more i q p b r hn h st _ ih =>
    have hm := (moves_iff I B (adv B i b,p) b i q).mpr ⟨st,hn,h,rfl⟩
    exact hc.2.2 _ ih (by simp) (b,vertex I T B a S i q ((b,p)::r))
      (List.mem_map.mpr ⟨(b,i,q),hm,rfl⟩)

theorem exact_nodes (v : Node B S) :
    v ∈ nodes B S (model I T B a S) ↔ Real I T B a S v := by
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact (recorded I T B a S e he).1
  · rintro ⟨i,q,r,ht,rfl⟩
    exact present I T B a S ht

end Subtail.FP.Recover
