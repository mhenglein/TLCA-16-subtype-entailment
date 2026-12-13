import Subtail.FPMax
import Subtail.FPEval

/-! An executable first-return check. The candidates at a key are exact
responses of single legal suffixes, including both tables at all inputs. -/
namespace Subtail.FP.Max
open RankQuery RankQueryCoverage RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k)

abbrev Key := Pos B × Bool × Fin k
abbrev Store (D : Type) := State (Key B) (PairT D)

/-- Solve each cut once, independently of the cursor and suffix. -/
def oldSolution (ax : Bool × D) : List D :=
  let G := prefixGraph I B
  List.ofFn (settle (baseStep T ax.1 G ax.2) (base_mono T ax.1 G ax.2) 0 (Nat.zero_le _)).val

def expandWith (v : Bool × D → Pos B → D) (s : Store B D) (key : Key B) : List (PairT D) :=
  let (i,a,q) := key
  let c := oldColour I B i
  let u := fun x => row (prefixGraph I B) (v (a,x)) i
  if clear I c q then
    if i.val = B.word.length then [lastT I T c a q u]
    else EnumF.all.flatMap fun b => EnumF.all.flatMap fun p =>
      if step I p b = some q then
        (s (adv B i b,a,p)).map (nextT I T c a q b u)
      else []
  else []

def expand := expandWith I T B (fun ax => base T ax.1 (prefixGraph I B) ax.2)

theorem expand_last (s : Store B D) (a : Bool) (q : Fin k) (t : PairT D) :
    t ∈ expand I T B s (endpoint B,a,q) ↔
    clear I (oldColour I B (endpoint B)) q = true ∧
    t = pair I T B a (endpoint B) q [] := by
  simp [expand, expandWith, endpoint, pair] <;> exact fun _ => Iff.rfl

theorem expand_more (s : Store B D) (i : Pos B) (a : Bool) (q : Fin k) (t : PairT D)
    (hn : i.val ≠ B.word.length) :
    t ∈ expand I T B s (i,a,q) ↔
    clear I (oldColour I B i) q = true ∧
    ∃ b p, step I p b = some q ∧ ∃ u ∈ s (adv B i b,a,p),
      nextT I T (oldColour I B i) a q b (rows I T B a i) u = t := by
  simp [expand, expandWith, hn, EnumF.all, EnumF.mem] <;> exact fun _ => Iff.rfl

def Exact (s : Store B D) :=
  ∀ i a q t, t ∈ s (i,a,q) → ∃ rest, Tail I B i q rest ∧ pair I T B a i q rest = t

theorem expand_exact {s : Store B D} (hs : Exact I T B s) : Exact I T B (expand I T B s) := by
  intro i a q t ht
  by_cases hn : i.val = B.word.length
  · have hi : i = endpoint B := Fin.ext hn
    subst i
    obtain ⟨hc,he⟩ := (expand_last I T B s a q t).mp ht
    exact ⟨[],.last hc,he.symm⟩
  · obtain ⟨hc,b,p,hp,u,hu,rfl⟩ := (expand_more I T B s i a q t hn).mp ht
    obtain ⟨rest,hr,rfl⟩ := hs _ _ _ _ hu
    exact ⟨(b,p)::rest,.more hn hc hp hr,rfl⟩

variable (prune : Bool)

def invariant (s : Store B D) :=
  Exact I T B s ∧ (prune = true → ∀ key, Antichain (s key))

theorem round_ok (s : Store B D) (hs : invariant I T B prune s) :
    invariant I T B prune (grow prune s (expand I T B s)) := by
  unfold grow
  constructor
  · intro i a q t ht
    rcases List.mem_append.mp (survivor prune ht) with h | h
    · exact expand_exact I T B hs.1 _ _ _ _ h
    · exact hs.1 _ _ _ _ h
  · rintro rfl key
    exact maximal _

/-- Materializing the old values here avoids re-solving the old graph for
each comparison. The proof identifies the cached rule with the abstract one. -/
def output : {s : Store B D // invariant I T B prune s ∧ closed s (expand I T B s) = true} :=
  let data := materialize (oldSolution I T B)
  let gen := expandWith I T B (fun ax i => ((read [] data ax)[i.val]?).getD Dom.bot)
  have he : gen = expand I T B := by
    unfold gen data expand
    rw [cache_eq]
    apply congrArg (expandWith I T B)
    funext ax i
    have solved := (settle (baseStep T ax.1 (prefixGraph I B) ax.2)
      (base_mono _ _ _ _) 0 (Nat.zero_le _)).property
    simp [oldSolution, base, solved]
    erw [dif_pos i.isLt]
    rfl
  let out := solve prune gen (invariant I T B prune) (by rw [he]; exact round_ok I T B prune)
    (fun _ => []) ⟨fun _ _ _ _ h => (by cases h),fun _ _ => .nil⟩
  ⟨out.val, out.property.1, by rw [← he]; exact out.property.2⟩

abbrev lists := (output I T B prune).val

theorem antichain (key : Key B) : Antichain (lists I T B true key) :=
  (output I T B true).property.1.2 rfl key

theorem complete {i : Pos B} {q : Fin k} {rest : List (Bool × Fin k)}
    (a : Bool) (ht : Tail I B i q rest) :
    ∃ t ∈ lists I T B prune (i,a,q), pair I T B a i q rest ⊑ t := by
  let s := lists I T B prune
  have hc := closed_iff.mp (output I T B prune).property.2
  induction ht with
  | last h => exact hc _ _ ((expand_last I T B s a _ _).mpr ⟨h,rfl⟩)
  | @more i q p b rest hn h st _ ih =>
    obtain ⟨u,hu,hle⟩ := ih
    obtain ⟨t,ht,hnext⟩ := hc _ _ ((expand_more I T B s i a q _ hn).mpr
      ⟨h,b,p,st,u,hu,rfl⟩)
    exact ⟨t,ht,Dom.trans (next_mono I T _ _ _ _ (fun _ => Dom.refl _) hle) hnext⟩

/-- The represented downset is independent of the deletion policy.
The single suffix inside the existential supports both full tables. -/
theorem covers_iff_tail (i : Pos B) (a : Bool) (q : Fin k) (r : PairT D) :
    covers (lists I T B prune (i,a,q)) r = true ↔
      ∃ rest, Tail I B i q rest ∧ r ⊑ pair I T B a i q rest := by
  rw [covers_iff]
  constructor
  · rintro ⟨t,ht,hle⟩
    obtain ⟨rest,h,rfl⟩ := (output I T B prune).property.1.1 _ _ _ _ ht
    exact ⟨rest,h,hle⟩
  · rintro ⟨rest,h,hle⟩
    obtain ⟨t,ht,le⟩ := complete I T B prune a h
    exact ⟨t,ht,Dom.trans hle le⟩

theorem same_coverage : down (lists I T B true) = down (lists I T B false) := by
  funext ⟨i,a,q⟩ r
  exact Bool.eq_iff_iff.mpr ((covers_iff_tail I T B true i a q r).trans
    (covers_iff_tail I T B false i a q r).symm)

def check : Bool :=
  let s := lists I T B prune
  someF fun a => someF fun p =>
    (step I p a == some (B.label B.word.length)) &&
    (s (adv B (parent B) a,a,p)).any (wins T)

theorem check_correct (hB : SafeReference I B) :
    check I T B prune = true ↔
      ∃ C, FirstReturnExt I B C ∧ T.check (prefixGraph I C) = true := by
  simp only [check,someF_iff,Bool.and_eq_true,beq_iff_eq,List.any_eq_true]
  have exacts := (output I T B prune).property.1.1
  constructor
  · rintro ⟨a,p,st,t,ht,hw⟩
    obtain ⟨rest,hr,rfl⟩ := exacts _ _ _ _ ht
    have he := legal_safe_extension hB (show Legal I B a p rest from ⟨st,hr⟩)
    let X : Ext I B := ⟨a,p,rest,hB.nonempty,he.firstReturn,he.safe⟩
    exact ⟨X.C,he,(wins_iff T X).mp hw⟩
  · rintro ⟨C,hC,hcheck⟩
    obtain ⟨X,e⟩ := exists_ext I B C hB hC
    rw [e] at hcheck
    have hl := (legal_and_result T X).1
    obtain ⟨t,ht,hle⟩ := complete I T B prune X.a hl.2
    refine ⟨X.a,X.p,hl.1,t,ht,?_⟩
    obtain ⟨rest,hr,rfl⟩ := exacts _ _ _ _ ht
    have he := legal_safe_extension hB (show Legal I B X.a X.p rest from ⟨hl.1,hr⟩)
    let Y : Ext I B := ⟨X.a,X.p,rest,hB.nonempty,he.firstReturn,he.safe⟩
    exact (wins_iff T Y).mpr (lower_wins T Y hle ((wins_iff T X).mpr hcheck))

theorem same_pre (hB : SafeReference I B) :
    check I T B true = (pre I T).check (prefixGraph I B) :=
  Bool.eq_iff_iff.mpr ((check_correct I T B true hB).trans (pre_correct I T B hB).symm)

end Subtail.FP.Max
