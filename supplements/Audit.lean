import Lean
import Subtail.TerminalBudgetAudit

open Lean

/- Inspect all module constants, including generated helpers. Check the
executable entry points separately from the correctness proofs. -/
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := [`Subtail.TerminalBudgetPilot, `Subtail.TerminalBudgetStarts,
    `Subtail.TerminalBudgetAudit]
  let runtime := [`Subtail.TerminalRealization.constraints, `Subtail.SummaryAutomaton.summaryInstance,
    `Subtail.TerminalBudgetPilot.realized, `Subtail.TerminalBudgetStarts.start,
    `Subtail.TerminalBudgetStarts.pair, `Subtail.necessaryCheck, `Subtail.sufficientCheck]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "missing module {m}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    if names.isEmpty then throwError "empty module {m}"
    for n in names do
      let ax ← collectAxioms n
      IO.println s!"{n} depends on axioms: {ax.toList}"
      for a in ax do
        unless [`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "unexpected axiom {a} in {n}"
    IO.println s!"Audited {names.size} declarations in {m}"
  for n in runtime do
    unless env.contains n do throwError "missing entry point {n}"
    let ax ← collectAxioms n
    for a in ax do
      unless [`propext, `Quot.sound].contains a do
        throwError "unexpected runtime dependency {a} in {n}"
    IO.println s!"Executable {n} uses {ax.toList}"
