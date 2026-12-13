import Subtail.FPNestEval
import Lean

/-! Count transitive project declarations as in fp_compare.lean. -/
open Lean
private partial def visit (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: ns =>
    if seen.contains n then visit env ns seen else
    match env.find? n with
    | none => visit env ns seen
    | some ci =>
      let deps := (ci.value? (allowOpaque := true)).toList ++ [ci.type]
      visit env (deps.foldl (fun l e => e.getUsedConstants.toList ++ l) ns) (seen.insert n)

namespace Subtail.FP.Nest
open RankQuery RankQueryUnwind RankQueryFinishTrace
variable {k : Nat} {D : Type} [Dom D] [EnumF D]

theorem reuse_correct (I : Instance k) (T : Test k D) (B : Reference k) (hB : SafeReference I B) :
    reuse I T B = true ↔ ∃ C, FirstReturnExt I B C ∧ T.check (prefixGraph I C) = true := by
  rw [reuse_eq]
  exact Sparse.check_correct I T B hB

theorem finish_correct (I : Instance k) (n : Nat) (B : Reference k) (hB : SafeReference I B) :
    check I (finish I) B n = true ↔
      ∃ C, Promotes I n B C ∧ Sat (prefixGraph I C) (finishQuery I) := by
  simp only [check_correct _ _ _ _ hB,finish_iff]

-- Match the two evaluators used by the timing harness on arbitrary tests.
theorem sparse_pre_correct (I : Instance k) (T : Test k D) (B : Reference k) (hB : SafeReference I B) :
    Sparse.check I (pre I T) B = true ↔
      ∃ C, Promotes I 2 B C ∧ T.check (prefixGraph I C) = true := by
  rw [Sparse.check_correct _ _ _ hB]
  constructor
  · rintro ⟨A,ha,ok⟩
    obtain ⟨C,hc,h⟩ := (pre_correct I T A ha.safe).mp ok
    exact ⟨C,.step ha (.step hc (.refl C)),h⟩
  · rintro ⟨C,hc,ok⟩
    obtain ⟨A,ha,h⟩ := promotes_succ_iff.mp hc
    obtain ⟨E,he,hz⟩ := promotes_succ_iff.mp h
    exact ⟨A,ha,(pre_correct I T A ha.safe).mpr ⟨C,promotes_zero_eq hz ▸ he,ok⟩⟩

theorem two_correct [Code D] (I : Instance k) (T : Test k D) (B : Reference k) (hB : SafeReference I B) :
    check I T B 2 = true ↔ ∃ C, Promotes I 2 B C ∧ T.check (prefixGraph I C) = true :=
  check_correct I T B 2 hB

end Subtail.FP.Nest

open Subtail.FP
run_cmd do
  let env ← getEnv
  for n in [``Sparse.check_correct, ``Nest.reuse_eq, ``Nest.reuse_correct, ``depth_correct,
            ``Nest.sparse_pre_correct, ``Nest.two_correct, ``Nest.finish_correct, ``Nest.check_correct, ``Nest.same_depth] do
    let all := visit env [n]
    if all.contains ``sorryAx then throwError "Placeholder in {n}"
    logInfo m!"{n} {(all.toList.filter fun c => c.getRoot == `Subtail).length}"
  let proof := visit env [``Nest.finish_correct]
  for n in [``depth_correct, ``depth, ``pre, ``scan, ``Sparse.check_correct] do
    if proof.contains n then throwError "Unexpected dependency {n}"
  for n in [``Nest.check, ``Nest.reuse] do
    if (visit env [n]).contains ``Classical.choice then throwError "Choice in {n}"

#print axioms Nest.reuse
#print axioms Nest.reuse_eq
#print axioms Nest.check
#print axioms Nest.outer_spec
#print axioms Nest.check_correct
#print axioms Nest.finish_correct
#print axioms Nest.same_depth
#print axioms Sparse.check_correct
#print axioms depth_correct
