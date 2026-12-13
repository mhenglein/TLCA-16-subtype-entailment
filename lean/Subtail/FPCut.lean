import Subtail.FPSuffix
import Subtail.RankQueryCoverage

/-! Identify the single-entry feedback calculation with the literal graph.
Only the graph surgery facts near the beginning of RankQueryCoverage are used. -/
namespace Subtail.FP
open RankQuery RankQueryCompiler RankQueryCoverage RankQueryFinishTrace
open RankQuerySound (colB extRef extRef_getElem? extRef_label_add stateAt)

variable {k : Nat} {I : Instance k} {B : Reference k}
variable {D : Type} [Dom D] (T : Test k D) (E : Ext I B)

def first : Pos E.C := ⟨B.word.length+1, Nat.succ_lt_succ E.m_lt_N⟩
def incl (i : Pos B) : Pos E.C :=
  ⟨i.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt E.m_lt_N))⟩

def readCut (x : D) (z : Pos E.C → D) (j : Pos E.C) (l : Label) : D :=
  match (prefixGraph I E.C).edge j l with
  | none => Dom.bot
  | some v => if (⟨v.val, v.isLt⟩ : Pos E.C) = first E then x else z v

def cut (x : D) (z : Pos E.C → D) (j : Pos E.C) : D :=
  T.rule ((prefixGraph I E.C).colour j) (readCut E x z j)

theorem cut_mono {x y : D} {u v : Pos E.C → D} (hx : x ⊑ y) (hu : u ⊑ v) :
    cut T E x u ⊑ cut T E y v := by
  intro j
  apply T.mono
  intro l
  unfold readCut
  cases (prefixGraph I E.C).edge j l with
  | none => exact Dom.refl _
  | some i =>
    dsimp only
    split
    · exact hx
    · exact hu _

theorem closed_eq :
    T.sys (prefixGraph I E.C) = fun z => cut T E (z (first E)) z := by
  funext z j
  apply congrArg (T.rule _)
  funext l
  unfold row readCut
  cases (prefixGraph I E.C).edge j l with
  | none => rfl
  | some i =>
    change z i = if (⟨i.val,i.isLt⟩ : Pos E.C) = first E then z (first E) else z i
    split
    · next hi => exact congrArg z hi
    · rfl

theorem read_some (x : D) (z : Pos E.C → D) {j : Pos E.C} {l : Label} {v : Pos E.C}
    (h : E.edge j.val (Nat.le_of_lt_succ j.isLt) l = some v.val) :
    readCut E x z j l = if v = first E then x else z v := by
  obtain ⟨hv,he⟩ := E.edge_fin (Nat.le_of_lt_succ j.isLt) h
  have he' : (prefixGraph I E.C).edge j l = some v := he
  simp only [readCut, he']

theorem read_old_edge (x : D) (z : Pos E.C → D) {j : Pos E.C} {l : Label}
    (v : Pos B) (h : E.edge j.val (Nat.le_of_lt_succ j.isLt) l = some v.val) :
    readCut E x z j l = z (incl E v) := by
  rw [read_some E x z (v := incl E v) h, if_neg]
  intro he
  have hv : v.val = B.word.length + 1 := congrArg Fin.val he
  exact (Nat.ne_of_lt v.isLt) hv

theorem read_entrance (x : D) (z : Pos E.C → D) {j : Pos E.C} {l : Label}
    (h : E.edge j.val (Nat.le_of_lt_succ j.isLt) l = some (B.word.length+1)) :
    readCut E x z j l = x := by
  rw [read_some E x z (v := first E) h, if_pos rfl]

theorem read_forward (x : D) (z : Pos E.C → D) {j : Pos E.C} {l : Label}
    (hj : B.word.length < j.val) (hn : j.val < E.N)
    (h : E.edge j.val (Nat.le_of_lt_succ j.isLt) l = some (j.val+1)) :
    readCut E x z j l = z ⟨j.val+1,Nat.succ_lt_succ hn⟩ := by
  rw [read_some E x z (v := ⟨j.val+1,Nat.succ_lt_succ hn⟩) h, if_neg]
  intro he
  have hv : j.val + 1 = B.word.length + 1 := congrArg Fin.val he
  omega

theorem old_cut (x : D) (z : Pos E.C → D) (i : Pos B) :
    cut T E x z (incl E i) =
      baseStep T E.a (prefixGraph I B) x (fun j => z (incl E j)) i := by
  have h := Nat.le_of_lt_succ i.isLt
  have hn : i.val < E.N := Nat.lt_of_le_of_lt h E.m_lt_N
  have hc : (prefixGraph I E.C).colour (incl E i) =
      coreMap E.a ((prefixGraph I B).colour i) := E.colC_old h
  unfold cut baseStep old
  rw [hc]
  apply congrArg (T.rule _)
  funext l
  have he : ((prefixGraph I B).colour i).isEnd = decide (i.val = B.word.length) := rfl
  cases l with
  | F =>
    have ff : (Label.F == Label.S || Label.F == Label.K E.a) = false := rfl
    simp only [redirect, ff, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact read_old_edge E x z (j := incl E i) (l := .F)
      ⟨_,Nat.lt_succ_of_le (failureParent_take_le B.word i.val)⟩
      (E.edge_F_old h (Nat.le_of_lt hn))
  | S =>
    have hs := E.edge_S (Nat.le_of_lt hn)
    rw [if_pos hn] at hs
    by_cases eq : i.val = B.word.length
    · simp only [redirect, he, eq, decide_true, Bool.true_and, beq_self_eq_true,
        Bool.true_or, ↓reduceIte]
      exact read_entrance E x z (by simpa only [incl, eq] using hs)
    · have lt : i.val < B.word.length := Nat.lt_of_le_of_ne h eq
      simp only [redirect, he, decide_eq_false eq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [read_old_edge E x z (j := incl E i) (l := .S) ⟨i.val+1,Nat.succ_lt_succ lt⟩ hs]
      simp [row, prefixGraph, lt]
  | K b =>
    by_cases eq : i.val = B.word.length
    · have hk : E.edge i.val (Nat.le_of_lt hn) (.K b) =
          some (if b = E.a then B.word.length+1 else advance B.word i.val b) := by
        simpa only [eq] using E.edge_K_m (Nat.le_of_lt E.m_lt_N) b
      by_cases ba : b = E.a
      · subst b
        rw [if_pos rfl] at hk
        simpa [redirect, he, eq] using
          (read_entrance E x z (j := incl E i) (l := .K E.a) hk)
      · rw [if_neg ba] at hk
        have n : (Label.K b == Label.K E.a) = false := by simp [ba]
        simp only [redirect, he, eq, n, Bool.or_false]
        exact read_old_edge E x z (j := incl E i) (l := .K b) (adv B i b) hk
    · simp only [redirect, he, decide_eq_false eq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact read_old_edge E x z (j := incl E i) (l := .K b) (adv B i b)
        (E.edge_K_old (Nat.lt_of_le_of_ne h eq) (Nat.le_of_lt hn) b)

variable [EnumF D]

def vals (x : D) := mu (cut T E x)

theorem vals_old (x : D) (i : Pos B) :
    vals T E x (incl E i) = base T E.a (prefixGraph I B) x i :=
  congrFun (project (f := cut T E x) (fun {_ _} h => cut_mono T E (Dom.refl _) h)
    (base_mono T E.a (prefixGraph I B) x) (fun z i => z (incl E i)) rfl
    (fun z => funext (old_cut T E x z))) i

theorem vals_eq (x : D) (j : Pos E.C) :
    vals T E x j = cut T E x (vals T E x) j :=
  congrFun (mu_eq (f := cut T E x) (fun {_ _} h => cut_mono T E (Dom.refl _) h)) j

theorem feedback_eq :
    T.value (prefixGraph I E.C) =
      vals T E (mu (fun x => vals T E x (first E))) := by
  unfold Test.value
  rw [closed_eq T E]
  exact feedback (cut T E) (fun z => z (first E)) (cut_mono T E)
    (fun {_ _} h => h _)

end Subtail.FP
