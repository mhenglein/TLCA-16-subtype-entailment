import Subtail.FPSparseCheck

/-! Reuse solved old graphs while the input set grows. Only the new row
needs a cut solve. The suffix saturation must still see the enlarged set. -/
namespace Subtail.FP.Nest
open Sparse RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D)

abbrev Memo := {data : List (List D) // data = S.map (fun x => Max.oldSolution I T B (a,x))}

def addLeaf (x : D) (c : Memo I T B a S) : Memo I T B a (x::S) :=
  ⟨Max.oldSolution I T B (a,x)::c.val,by rw [c.property]; rfl⟩

def fetchLeaf (c : Memo I T B a S) : List (Table S) :=
  let v := fun (j : Ix S) (i : Pos B) => ((c.val[j.val]?.getD [])[i.val]?).getD Dom.bot
  let gen := expandWith I T B a S v
  have he : gen = Sparse.expand I T B a S := by
    unfold gen Sparse.expand
    apply congrArg (expandWith I T B a S)
    funext j i
    have solved := (settle (baseStep T a (prefixGraph I B) S[j.val])
      (base_mono _ _ _ _) 0 (Nat.zero_le _)).property
    simp [v,c.property,Max.oldSolution,cuts,base,solved]
    erw [dif_pos i.isLt]
    rfl
  let out := Max.solve true gen (Exact I T B a S) (by rw [he]; exact round_ok I T B a S)
    (fun _ => []) (fun _ _ _ h => by cases h)
  EnumF.all.flatMap fun p =>
    if step I p a = some (B.label B.word.length) then out.val (adv B (parent B) a,p) else []

private theorem same_solve {K A : Type} [EnumF K] [Dom A] [EnumF A]
    {f g : Max.State K A → Max.State K A} {P : Max.State K A → Prop}
    {hf : ∀ s, P s → P (Max.grow true s (f s))} {hg : ∀ s, P s → P (Max.grow true s (g s))}
    {s : Max.State K A} {hs : P s} (he : f = g) :
    (Max.solve true f P hf s hs).val = (Max.solve true g P hg s hs).val := by
  subst g
  rfl

theorem cached_eq (c : Memo I T B a S) : fetchLeaf I T B a S c = Sparse.starts I T B a S := by
  unfold fetchLeaf Sparse.starts Sparse.lists Sparse.output
  dsimp only
  congr 1
  funext p
  split
  · apply congrFun
    apply same_solve
    apply congrArg (expandWith I T B a S)
    funext j i
    simp [Max.cache_eq,c.property]
  · rfl

def resume (S : List D) (c : Memo I T B a S) : Bool :=
  match inspect T S (fetchLeaf I T B a S c) with
  | .done b => b
  | .ask x _hx => resume (x::S) (addLeaf I T B a S x c)
termination_by above (seen S) EnumF.all
decreasing_by exact shorter S _hx

theorem resume_eq (c : Memo I T B a S) : resume I T B a S c = (Sparse.run I T B a S).1 := by
  induction S,c using resume.induct I T B a with
  | case1 s c b h =>
    rw [resume,h,Sparse.run,trial,← cached_eq I T B a s c,h]
  | case2 s c x hx h ih =>
    rw [resume,h,Sparse.run,trial,← cached_eq I T B a s c,h]
    exact ih

def reuse := someF fun b => resume I T B b [] ⟨[],rfl⟩

theorem reuse_eq : reuse I T B = Sparse.check I T B := by
  unfold reuse Sparse.check
  simp only [resume_eq]

end Subtail.FP.Nest
