import Subtail.FPRecoverGraph

/-! A forward search independent of the response domain, test and sample.
A suffix at a key outside this search can never contribute to an entry. -/
namespace Subtail.FP.Trim
open Recover RankQuery RankQueryFinishTrace
variable {k : Nat} (I : Instance k) (B : Reference k) (a : Bool)

def starts : List (Key B) :=
  EnumF.all.flatMap fun p =>
    if step I p a = some (B.label B.word.length) then [(adv B (parent B) a,p)] else []

def children (v : Key B) : Arcs (Key B) :=
  if v.1.val ≠ B.word.length ∧ clear I (oldColour I B v.1) v.2 = true then
    EnumF.all.flatMap fun b => EnumF.all.flatMap fun p =>
      if step I p b = some v.2 then [(b,adv B v.1 b,p)] else []
  else []

def forward := (walk (children I B) [] (starts I B a)).map Prod.fst

inductive Prefix : Key B → Prop
  | first {p : Fin k} (st : step I p a = some (B.label B.word.length)) :
      Prefix (adv B (parent B) a,p)
  | next {i : Pos B} {p q : Fin k} {b : Bool} (pre : Prefix (i,q))
      (hn : i.val ≠ B.word.length) (hc : clear I (oldColour I B i) q = true)
      (st : step I p b = some q) : Prefix (adv B i b,p)

theorem forward_iff (v : Key B) : v ∈ forward I B a ↔ Prefix I B a v := by
  have hc := walk_closed (children I B) [] (starts I B a)
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    refine (walk_sound (children I B) (Prefix I B a) ?_ [] (starts I B a)
      (by intro e h; cases h) ?_ _ he).1
    · rintro ⟨i,q⟩ hp edge h
      unfold children at h
      split at h
      · rename_i ok
        obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨p,_,h⟩ := List.mem_flatMap.mp h
        split at h
        · rename_i hs
          cases List.mem_singleton.mp h
          exact .next hp ok.1 ok.2 hs
        · cases h
      · cases h
    · intro w hw
      obtain ⟨p,_,h⟩ := List.mem_flatMap.mp hw
      split at h
      · rename_i hs
        cases List.mem_singleton.mp h
        exact .first hs
      · cases h
  · intro h
    induction h with
    | @first p st =>
      exact hc.1 _ (List.mem_flatMap.mpr ⟨p,EnumF.mem _,by simp [st]⟩)
    | @next i p q b _ hn h st ih =>
      refine hc.2.2 _ ih (by simp) (b,adv B i b,p) ?_
      unfold children
      rw [if_pos ⟨hn,h⟩]
      exact List.mem_flatMap.mpr ⟨b,EnumF.mem _,List.mem_flatMap.mpr
        ⟨p,EnumF.mem _,by simp [st]⟩⟩

theorem descend {i : Pos B} {p q : Fin k} {b : Bool}
    (h : (i,q) ∈ forward I B a) (hn : i.val ≠ B.word.length)
    (hc : clear I (oldColour I B i) q = true) (st : step I p b = some q) :
    (adv B i b,p) ∈ forward I B a :=
  (forward_iff _ _ _ _).mpr (.next ((forward_iff _ _ _ _).mp h) hn hc st)

end Subtail.FP.Trim
