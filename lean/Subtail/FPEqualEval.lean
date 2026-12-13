import Subtail.FPEqualFinish

/-! Reuse the original solver after replacing only the initial comparison.
Equality of the selected lists preserves both the cache and tie breaking. -/
namespace Subtail.FP.Equal
open RankQuery RankQueryCoverage RankQueryFinishTrace RankQueryUnwind Live Sparse Recover Nest
variable {k : Nat} {D : Type} [Dom D] [EnumF D]
variable (I : Instance k) (T : Test k D) (B : Reference k) (a : Bool)
variable (m : Method I T) (plan : Overlap.Plan D)

def dominates (q p : Fin k) := compatible I q p && (m B a).le q p

theorem matches_iff (q p : Fin k) :
    dominates I T B a m q p = true ↔ Poset.Dominated I T B a q p := by
  simp only [dominates,Prepared.le,Bool.and_eq_true,Poset.compatible_iff,Prepared.spec,Poset.Dominated]

/-- Keep preparation outside the comparison closure in native code.
Otherwise Lean can move it inside and solve the same cuts for each pair. -/
@[noinline] def pruneWith (test : Prepared I T B a) (qs : List (Fin k)) : List (Fin k) :=
  prune (fun q p => compatible I q p && test.le q p) qs

def select (qs : List (Fin k)) := pruneWith I T B a (m B a) qs

theorem select_eq (qs : List (Fin k)) :
    select I T B a m qs = Poset.select I T B a plan qs := by
  unfold select pruneWith Poset.select
  apply congrArg (fun cmp => prune cmp qs)
  funext q p
  apply congrArg (fun b => compatible I q p && b)
  exact Bool.eq_iff_iff.mpr (((m B a).spec q p).trans
    (Poset.compare_iff I T B a plan q p).symm)

def chosen := select I T B a m (stopsAt I B a)

theorem chosen_eq : chosen I T B a m = Poset.chosen I T B a plan :=
  select_eq I T B a m plan _

theorem uniform (hB : SafeReference I B) (X : Ext I B) (hx : X.a = a) :
    ∃ Y : Ext I B, Y.a = a ∧ Live.terminal Y.p Y.rest ∈ chosen I T B a m ∧
      response I T B X ⊑ response I T B Y ∧
      ∀ (s : List D) (c : Poset.Cache I T B a plan s),
        restrict s (response I T B Y) ∈ entries I B a s c.val := by
  rw [chosen_eq I T B a m plan]
  exact Poset.uniform I T B a plan hB X hx

def initial : Poset.Cache I T B a plan [] :=
  let f := Trim.forward I B a
  let qs := select I T B a m (candidates I B f)
  let rs := roots I T B a qs []
  let step := fun v => (arcs I T B a [] v).filter fun e => decide (e.2.1 ∈ f)
  ⟨(rs,Recover.walk step [] rs), by
    dsimp only [rs,qs,f]
    rw [select_eq I T B a m plan]
    rfl⟩

theorem initial_eq : initial I T B a m plan = Poset.initial I T B a plan := by
  apply Subtype.ext
  simp only [initial,Poset.initial,select_eq I T B a m plan]

def leaf := refineRows (Poset.fetch I T B a plan) (Poset.add I T B a plan) []
  (initial I T B a m plan)

theorem leaf_eq : leaf I T B a m plan = Poset.leaf I T B a plan := by
  rw [leaf,initial_eq]
  rfl

variable [Code D]

/-- The certificate is for T. A lifted test is a different rule. -/
def check (n : Nat) : Bool :=
  if n = 1 then (EnumF.all.flatMap fun bit => (leaf I T B bit m plan).1).any T.ok
  else Poset.check I T B n plan

theorem same_poset (n : Nat) : check I T B m plan n = Poset.check I T B n plan := by
  unfold check
  split
  · subst n
    simp only [leaf_eq,Poset.check,Poset.levels]
  · rfl

theorem check_correct (n : Nat) (hB : SafeReference I B) :
    check I T B m plan n = true ↔ ∃ C, Promotes I n B C ∧ T.check (prefixGraph I C) = true := by
  rw [same_poset]
  exact Poset.check_correct I T B n plan hB

end Subtail.FP.Equal
