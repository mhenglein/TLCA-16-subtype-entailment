import Subtail.FPMaxEval

/-! Saturate for a single first bit using only the input rows listed in S.
A response at one input never needs the child at a different input. -/
namespace Subtail.FP.Sparse
open RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool) (S : List D)

abbrev Ix := Fin S.length
abbrev Table := Ix S → D × D
abbrev Store := Max.State (Pos B × Fin k) (Table S)

def restrict (r : PairT D) : Table S := fun j => (r.1 (S.get j), r.2 (S.get j))

def last (v : Ix S → Pos B → D) (i : Pos B) (q : Fin k) : Table S :=
  fun j =>
    let u := fun _ : D => row (prefixGraph I B) (v j) i
    let y := (lastT I T (oldColour I B i) a q u).1 (S.get j)
    (y,y)

def more (v : Ix S → Pos B → D) (i : Pos B) (q : Fin k) (b : Bool)
    (t : Table S) : Table S :=
  fun j =>
    let u := fun _ : D => row (prefixGraph I B) (v j) i
    let child := (fun _ : D => (t j).1, fun _ : D => (t j).2)
    ((nextT I T (oldColour I B i) a q b u child).1 (S.get j), (t j).2)

theorem more_mono (v : Ix S → Pos B → D) (i : Pos B) (q : Fin k) (b : Bool) :
    Mono (more I T B a S v i q b) := by
  intro t w h j
  let u := fun _ : D => row (prefixGraph I B) (v j) i
  let child := fun r : Table S => (fun _ : D => (r j).1, fun _ : D => (r j).2)
  have hs : child t ⊑ child w := ⟨fun _ => (h j).1,fun _ => (h j).2⟩
  exact ⟨(next_mono I T (oldColour I B i) a q b (u := u) (v := u)
    (fun _ => Dom.refl _) hs).1 (S.get j), (h j).2⟩

def expandWith (v : Ix S → Pos B → D) (s : Store B S) (key : Pos B × Fin k) :
    List (Table S) :=
  let (i,q) := key
  if clear I (oldColour I B i) q then
    if i.val = B.word.length then [last I T B a S v i q]
    else EnumF.all.flatMap fun b => EnumF.all.flatMap fun p =>
      if step I p b = some q then
        (s (adv B i b,p)).map (more I T B a S v i q b)
      else []
  else []

def cuts (j : Ix S) := base T a (prefixGraph I B) (S.get j)
def expand := expandWith I T B a S (cuts I T B a S)

theorem expand_last (s : Store B S) (q : Fin k) (t : Table S) :
    t ∈ expand I T B a S s (endpoint B,q) ↔
    clear I (oldColour I B (endpoint B)) q = true ∧
      t = restrict S (pair I T B a (endpoint B) q []) := by
  simp [expand, expandWith, endpoint] <;> exact fun _ => Iff.rfl

theorem expand_more (s : Store B S) (i : Pos B) (q : Fin k) (t : Table S)
    (hn : i.val ≠ B.word.length) :
    t ∈ expand I T B a S s (i,q) ↔
    clear I (oldColour I B i) q = true ∧
    ∃ b p, step I p b = some q ∧ ∃ u ∈ s (adv B i b,p),
      more I T B a S (cuts I T B a S) i q b u = t := by
  simp [expand, expandWith, hn, EnumF.all, EnumF.mem]

def Exact (s : Store B S) :=
  ∀ i q t, t ∈ s (i,q) → ∃ rest, Tail I B i q rest ∧ restrict S (pair I T B a i q rest) = t

theorem round_ok (s : Store B S) (hs : Exact I T B a S s) :
    Exact I T B a S (Max.grow true s (expand I T B a S s)) := by
  intro i q t ht
  rcases List.mem_append.mp (Max.survivor true ht) with h | h
  · by_cases hn : i.val = B.word.length
    · have hi : i = endpoint B := Fin.ext hn
      subst i
      obtain ⟨hc,he⟩ := (expand_last I T B a S s q t).mp h
      exact ⟨[],.last hc,he.symm⟩
    · obtain ⟨hc,b,p,hp,u,hu,rfl⟩ := (expand_more I T B a S s i q t hn).mp h
      obtain ⟨rest,hr,rfl⟩ := hs _ _ _ hu
      exact ⟨(b,p)::rest,.more hn hc hp hr,rfl⟩
  · exact hs _ _ _ h

/-- Cache just the cuts indexed by S. Full-domain enumeration occurs only
in erased proofs of termination. -/
def output : {s : Store B S // Exact I T B a S s ∧ Max.closed s (expand I T B a S s) = true} :=
  let data := Max.materialize fun j : Ix S => Max.oldSolution I T B (a,S.get j)
  let gen := expandWith I T B a S (fun j i => ((Max.read [] data j)[i.val]?).getD Dom.bot)
  have he : gen = expand I T B a S := by
    unfold gen data expand
    rw [Max.cache_eq]
    apply congrArg (expandWith I T B a S)
    funext j i
    have solved := (settle (baseStep T a (prefixGraph I B) S[j.val])
      (base_mono _ _ _ _) 0 (Nat.zero_le _)).property
    simp [Max.oldSolution, cuts, base, solved]
    erw [dif_pos i.isLt]
    rfl
  let out := Max.solve true gen (Exact I T B a S) (by rw [he]; exact round_ok I T B a S)
    (fun _ => []) (fun _ _ _ h => by cases h)
  ⟨out.val,out.property.1,by rw [← he]; exact out.property.2⟩

abbrev lists := (output I T B a S).val

theorem complete {i : Pos B} {q : Fin k} {rest : List (Bool × Fin k)}
    (ht : Tail I B i q rest) :
    ∃ t ∈ lists I T B a S (i,q), restrict S (pair I T B a i q rest) ⊑ t := by
  let s := lists I T B a S
  have hc := Max.closed_iff.mp (output I T B a S).property.2
  induction ht with
  | last h => exact hc _ _ ((expand_last I T B a S s _ _).mpr ⟨h,rfl⟩)
  | @more i q p b rest hn h st _ ih =>
    obtain ⟨u,hu,hle⟩ := ih
    obtain ⟨t,ht,hnext⟩ := hc _ _ ((expand_more I T B a S s i q _ hn).mpr
      ⟨h,b,p,st,u,hu,rfl⟩)
    exact ⟨t,ht,Dom.trans (more_mono I T B a S (cuts I T B a S) i q b hle) hnext⟩

def starts : List (Table S) :=
  let s := lists I T B a S
  EnumF.all.flatMap fun p =>
    if step I p a = some (B.label B.word.length) then s (adv B (parent B) a,p) else []

theorem starts_iff (t : Table S) : t ∈ starts I T B a S ↔
    ∃ p, step I p a = some (B.label B.word.length) ∧
      t ∈ lists I T B a S (adv B (parent B) a,p) := by
  simp [starts, EnumF.all, EnumF.mem]

end Subtail.FP.Sparse
