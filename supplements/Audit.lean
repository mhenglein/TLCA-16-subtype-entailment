import Lean
import Subtail.TerminalBudgetPilot
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Subtail.TerminalBudgetPilot | throwError "module missing"
  let names := env.header.moduleData[idx.toNat]!.constNames
  for n in names do
    let ax ← collectAxioms n
    IO.println s!"{n} depends on axioms: {ax.toList}"
  IO.println s!"Audited {names.size} declarations in Subtail.TerminalBudgetPilot"
