import Subtail.Section12Grammar
import Subtail.Section12Flat
import Subtail.Section12Words

/-! Lift Proposition 12.1 from well-formed instances to all words.
Reject malformed strings by routing them to a fixed false comparison. -/
namespace Subtail.Section12.Syntax
open ExpressionNormalization

def twoNames : Names 2 where
  digits i := if i = 0 then [] else [true]
  distinct := by
    intro i j
    dsimp only
    split <;> split <;> simp <;> omega

def no : Free :=
  ⟨2,twoNames,[],.var 0,.var 1, by simp [forest,Expr.hasBot]⟩

theorem negative : ¬ constantFree.yes no := by
  intro h
  let ρ : TreeSemantics.Valuation 2 := fun i =>
    if i = 0 then TreeSemantics.product TreeSemantics.bottom TreeSemantics.bottom
    else TreeSemantics.bottom
  have m : ExprModels [] ρ := by simp [ExprModels]
  exact h ρ m [] trivial

def bad := constantFree.code no
def sanitize (w : Tape) := if valid .terms [] w then w else bad

inductive Phase where
  | parse (q : Mode)
  | rewind | copy | finish

def keep : Edit := ⟨0,[]⟩
def failInput : Instruction Phase Template := ⟨.finish,.stay,keep,[.lit bad]⟩

abbrev validator : Machine Template where
  Q := Phase
  finite := by
    refine ⟨[.parse .terms,.parse .name,.parse .accept,.rewind,.copy,.finish],fun q => ?_⟩
    cases q with
    | parse p => cases p <;> simp
    | _ => simp
  start := .parse .terms
  step p v := match p with
    | .parse q =>
      match v.symbol with
      | none => if q = .accept then some ⟨.rewind,.stay,keep,[]⟩ else some failInput
      | some a =>
        match token q v.b.isSome v.more a with
        | none => some failInput
        | some (q',d) => some ⟨.parse q',.right,d,[]⟩
    | .rewind =>
      if v.atStart then some ⟨.copy,.stay,keep,[]⟩
      else some ⟨.rewind,.left,keep,[]⟩
    | .copy => v.symbol.map (fun a => ⟨.copy,.right,keep,[.lit [a]]⟩)
    | .finish => none

theorem copy {k s} (h : charge s ≤ k) (l w : Tape) :
    Run validator fill k .copy ⟨l,w⟩ s w := by
  induction w generalizing l with
  | nil => exact .halt h rfl
  | cons a w ih =>
    exact Run.next (M := validator) (emit := fill) h ⟨.copy,.right,keep,[.lit [a]]⟩ rfl (ih (a :: l))

theorem rewind {k s} (h : charge s ≤ k) (l w : Tape) :
    Run validator fill k .rewind ⟨l,w⟩ s (l.reverse ++ w) := by
  induction l generalizing w with
  | nil => exact Run.next (M := validator) (emit := fill) h ⟨.copy,.stay,keep,[]⟩ rfl (copy h [] w)
  | cons a l ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact Run.next (M := validator) (emit := fill) h ⟨.rewind,.left,keep,[]⟩ rfl (ih (a :: w))

private theorem failed {k s q h} (space : charge s ≤ k)
    (e : validator.step q (view h s) = some failInput) :
    Run validator fill k q h s bad := by
  have r := Run.next (M := validator) (emit := fill) space failInput e
    (.halt space (by rfl))
  simpa [failInput,fill,expand] using r

theorem growth {q s a t d} (h : step q s a = some (t,d)) :
    charge (edit d s) ≤ charge s + 1 := by
  unfold step token at h
  split at h <;> (try split at h) <;> simp at h
  all_goals
    obtain ⟨_,rfl⟩ := h
    match s with
    | [] | [_] | _ :: _ :: _ => simp [edit,charge,fill] <;> omega

theorem check (q : Mode) (s : Store) (l w : Tape) {k} (cap : charge s + w.length ≤ k) :
    Run validator fill k (.parse q) ⟨l,w⟩ s (if valid q s w then l.reverse ++ w else bad) := by
  induction w generalizing q s l with
  | nil =>
    have space : charge s ≤ k := by simpa using cap
    cases q with
    | terms | name => exact failed space rfl
    | accept =>
      exact Run.next (M := validator) (emit := fill) space ⟨.rewind,.stay,keep,[]⟩ rfl (rewind space l [])
  | cons a w ih =>
    simp only [List.length_cons] at cap
    cases e : step q s a with
    | none =>
      have eq : valid q s (a :: w) = false := by simp [valid,e]
      rw [eq]
      apply failed (by omega)
      unfold step at e
      simp at e
      simp [validator,view,e]
    | some v =>
      obtain ⟨r,d⟩ := v
      have eq : valid q s (a :: w) = valid r (edit d s) w := by simp [valid,e]
      rw [eq]
      have h := ih r (edit d s) (a :: l) (by have := growth e; omega)
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at h
      have st : validator.step (.parse q) (view ⟨l,a :: w⟩ s) =
          some ⟨.parse r,.right,d,[]⟩ := by
        unfold step at e
        simp at e
        simp [validator,view,e]
      exact Run.next (M := validator) (emit := fill) (by omega) ⟨.parse r,.right,d,[]⟩ st h

def size (n : Nat) := n + bad.length

theorem process (w : Tape) : Exec (size w.length) (.stage validator) w (sanitize w) := by
  apply Exec.stage
  · exact Nat.le_add_right _ _
  · unfold sanitize size; split <;> omega
  · have r := check .terms [] [] w (k := size w.length) (by simp [size,charge])
    simpa [sanitize] using r

theorem input (w : Tape) : ∃ a : Free, sanitize w = constantFree.code a ∧
    (positives constantFree w ↔ constantFree.yes a) := by
  unfold sanitize
  split
  next e =>
    obtain ⟨a,ha⟩ := (valid_iff w).mp e
    refine ⟨a,ha.symm,⟨?_,fun h => ⟨a,ha,h⟩⟩⟩
    rintro ⟨b,hb,y⟩
    apply (free_meaning a).mp
    rw [ha,← hb]
    exact (free_meaning b).mpr y
  next e =>
    refine ⟨no,rfl,⟨?_,fun h => (negative h).elim⟩⟩
    rintro ⟨a,ha,_⟩
    exact (e ((valid_iff _).mpr ⟨a,ha⟩)).elim

/-- The unpromised word language, rejecting all malformed strings. -/
theorem lift (typed : PSpace constantFree) :
    PSpace (language (positives constantFree)) := by
  classical
  let f (w : Tape) := Classical.choose (input w)
  have r (w : Tape) := Classical.choose_spec (input w)
  refine precompose (P := language (positives constantFree)) (R := constantFree)
    f validator (f := size) (.add .id (.const _)) ?_ (fun w => (r w).2) typed
  intro w
  exact (r w).1 ▸ process w

end Subtail.Section12.Syntax
