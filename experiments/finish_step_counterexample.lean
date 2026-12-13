import Subtail.RankQueryFinishFacts

/-! The two-vertex example from issue 30. A finishing step checks the
destination. Source permission requires a run or a separate hypothesis. -/
namespace Subtail.FinishStepExample
open RankQuery RankQueryFinishFacts

def graph : Graph 1 where
  size := 2
  colour v := ⟨0, #v[false], if v = 0 then none else some false, v == 1, v == 0⟩
  edge v l := if v = 0 ∧ l = .K false then some 1 else none

abbrev observer := finishObserver toy 0
abbrev source : Node graph observer := ((0 : Fin 2), (0 : Fin 1))
abbrev target : Node graph observer := ((1 : Fin 2), (0 : Fin 1))

theorem step_without_permission :
    Step graph observer source target ∧ ¬ Allowed graph observer source ∧
    ¬ Run graph observer source target := by
  have forbidden : ¬ Allowed graph observer source := by
    rw [finish_allowed_iff]
    change ¬ true = false
    decide
  refine ⟨?_, forbidden, fun h => forbidden (allowed_of_run graph observer h)⟩
  exact (finish_step_iff toy 0 graph source target).mpr
    ⟨false, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms step_without_permission

end Subtail.FinishStepExample
