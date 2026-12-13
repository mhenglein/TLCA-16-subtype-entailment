import Subtail.FPScan

/-! At a cursor, a true scan bit represents a single finite return suffix.
Every legal suffix supplies its exact pair, even if its cursors repeat. -/
namespace Subtail.FP
open RankQuery RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k)

def rows (a : Bool) (h : Pos B) (x : D) :=
  row (prefixGraph I B) (base T a (prefixGraph I B) x) h

def pair (a : Bool) (h : Pos B) (q : Fin k) : List (Bool × Fin k) → PairT D
  | [] => lastT I T (oldColour I B h) a q (rows I T B a h)
  | (b,p) :: rest => nextT I T (oldColour I B h) a q b (rows I T B a h)
      (pair a (adv B h b) p rest)

abbrev sol := (pre I T).value (prefixGraph I B)

theorem read_old (G : Graph k) (w : At G → Layer k D) (i : At G) (a : Bool) (x : D) :
    atOld (row G w i) a x = row G (fun j => (w j).1 a x) i := by
  funext l
  unfold atOld row
  cases G.edge i l <;> rfl

theorem read_base (i : Pos B) (a : Bool) :
    atOld (row (prefixGraph I B) (sol I T B) i) a = rows I T B a i := by
  let G := prefixGraph I B
  funext x
  have h := project ((pre I T).sys_mono G) (base_mono T a G x)
    (fun w j => (w j).1 a x) rfl (by
      intro w
      funext j
      exact congrArg (old T a x (G.colour j)) (read_old G w j a x))
  erw [read_old G (sol I T B) i a x]
  exact congrArg (fun r => row G r i) h

theorem rowK {A : Type} [Dom A] (w : Pos B → A) (v : Pos B) (b : Bool) :
    row (prefixGraph I B) w v (.K b) = w (adv B v b) := rfl

theorem rowF {A : Type} [Dom A] (w : Pos B → A) :
    row (prefixGraph I B) w (endpoint B) .F = w (parent B) := by
  unfold row
  erw [end_edge I B]
  rfl

def Valid (w : Pos B → Layer k D) : Prop :=
  ∀ i a q s, (w i).2.1 a q s = true →
    ∃ rest, Tail I B i q rest ∧ s ⊑ pair I T B a i q rest

theorem valid : Valid I T B (sol I T B) := by
  let G := prefixGraph I B
  let f := (pre I T).sys G
  have hf : Mono f := (pre I T).sys_mono G
  suffices inv : ∀ w, w ⊑ mu f ∧ Valid I T B w →
      f w ⊑ mu f ∧ Valid I T B (f w) from
    (mu_ind (f := f) (fun w => w ⊑ mu f ∧ Valid I T B w)
      ⟨Dom.low _, fun _ _ _ _ h => Bool.noConfusion h⟩ inv).2
  rintro w ⟨hw,hvalid⟩
  refine ⟨Dom.trans (hf hw) (sub_of_eq (mu_eq hf).symm), ?_⟩
  intro i a q s hs
  change scan I T (oldColour I B i) (row G w i) a q s = true at hs
  have hu : ∀ x, atOld (row G w i) a x ⊑ rows I T B a i x := by
    rw [← read_base]
    exact fun x l => (row_mono G i hw l).1 a x
  by_cases he : i.val = B.word.length
  · have ei : i = endpoint B := Fin.ext he
    subst i
    have hc : (oldColour I B (endpoint B)).isEnd = true := decide_eq_true rfl
    simp only [scan, hc, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨[], .last hs.1, Dom.trans hs.2 (last_mono I T _ _ _ hu)⟩
  · have hc : (oldColour I B i).isEnd = false := decide_eq_false he
    simp only [scan, hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      someF_iff, beq_iff_eq, decide_eq_true_eq] at hs
    obtain ⟨cl,b,p,st,t,hit,le⟩ := hs
    obtain ⟨rest,ht,hsub⟩ := hvalid (adv B i b) a p t hit
    exact ⟨(b,p)::rest, .more he cl st ht,
      Dom.trans le (next_mono I T _ _ _ _ hu hsub)⟩

theorem scan_eq (i : Pos B) (a : Bool) (q : Fin k) (s : PairT D) :
    (sol I T B i).2.1 a q s =
      scan I T (oldColour I B i) (row (prefixGraph I B) (sol I T B) i) a q s :=
  congrArg (fun z => z.2.1 a q s) ((pre I T).value_eq (prefixGraph I B) i)

theorem exact_pair {i : Pos B} {q : Fin k} {rest : List (Bool × Fin k)}
    (a : Bool) (h : Tail I B i q rest) :
    (sol I T B i).2.1 a q (pair I T B a i q rest) = true := by
  induction h with
  | last clear =>
    have he : (oldColour I B (endpoint B)).isEnd = true := decide_eq_true rfl
    rw [scan_eq]
    simp only [scan,clear,he, ↓reduceIte, read_base, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨trivial, Dom.refl _⟩
  | @more i q p b rest hn hc hst _ ih =>
    have he : (oldColour I B i).isEnd = false := decide_eq_false hn
    rw [scan_eq]
    simp only [scan,hc,he,Bool.false_eq_true, ↓reduceIte, read_base, Bool.and_eq_true,
      someF_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨trivial,b,p,hst,_,ih,Dom.refl _⟩

def result (a : Bool) (p : Fin k) (rest : List (Bool × Fin k)) :=
  pair I T B a (adv B (parent B) a) p rest

theorem pre_iff :
    (pre I T).check (prefixGraph I B) = true ↔
      ∃ a p s, step I p a = some (B.label B.word.length) ∧
        (sol I T B (adv B (parent B) a)).2.1 a p s = true ∧ wins T s = true := by
  rw [Test.check_prefix]
  change (sol I T B (endpoint B)).2.2.2 = true ↔ _
  have hs : (sol I T B (endpoint B)).2.2.2 =
      someF (fun a => (row (prefixGraph I B) (sol I T B)
        (endpoint B) .F).2.2.1 a (B.label B.word.length)) :=
    congrArg (fun z => z.2.2.2) ((pre I T).value_eq (prefixGraph I B) (endpoint B))
  have hp : (sol I T B (parent B)).2.2.1 =
      start I T (row (prefixGraph I B) (sol I T B) (parent B)) :=
    congrArg (fun z => z.2.2.1) ((pre I T).value_eq (prefixGraph I B) (parent B))
  erw [hs, rowF I B (sol I T B), hp]
  simp only [start, someF_iff, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨a,p,h,s,ht,hw⟩
    exact ⟨a,p,s,h,ht,hw⟩
  · rintro ⟨a,p,s,h,ht,hw⟩
    exact ⟨a,p,h,s,ht,hw⟩

end Subtail.FP
