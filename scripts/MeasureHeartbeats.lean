import Lean

open Lean Elab

private def measureCommands : Frontend.FrontendM (Nat × Nat × Syntax) := do
  let mut total := 0
  let mut largest := 0
  let mut largestCommand := Syntax.missing
  repeat
    let (done, heartbeats) ← Lean.withHeartbeats Frontend.processCommand
    total := total + heartbeats
    if heartbeats > largest then
      largest := heartbeats
      largestCommand := (← get).commands.back!
    if done then
      break
  return (total, largest, largestCommand)

private def reportErrors (messages : MessageLog) : IO Unit := do
  for msg in messages.toList do
    if msg.severity == .error then
      IO.eprintln (← msg.toString)

unsafe def main (args : List String) : IO UInt32 := do
  let [file, setupPath] := args
    | throw <| IO.userError "expected a Lean source file and a Lake module setup file"
  let setup ← ModuleSetup.load setupPath
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let (headerSyntax, parserState, messages) ← Parser.parseHeader input
  if messages.hasErrors then
    reportErrors messages
    return 1

  let header : HeaderSyntax := ⟨headerSyntax⟩
  -- Heartbeats are thread-local. Run the parser, elaborator, kernel, and linters synchronously.
  let opts := Elab.async.set setup.options.toOptions false
  setup.dynlibs.forM Lean.loadDynlib
  Lean.enableInitializersExecution
  let (env, messages) ← processHeaderCore header.startPos (setup.imports?.getD header.imports)
    (setup.isModule || header.isModule) opts messages input (plugins := setup.plugins)
    (leakEnv := true) (mainModule := setup.name) (package? := setup.package?)
    (arts := setup.importArts)
  if messages.hasErrors then
    reportErrors messages
    return 1

  let opts ← Language.Lean.reparseOptions opts
  let commandState := Command.mkState env messages opts
  let ((total, largest, largestCommand), state) ←
    (measureCommands.run { inputCtx := input }).run
      { commandState, parserState, cmdPos := parserState.pos }
  if state.commandState.messages.hasErrors then
    reportErrors state.commandState.messages
    return 1

  let line := (input.fileMap.toPosition (largestCommand.getPos?.getD 0)).line
  IO.println <| (Json.mkObj [
    ("total_hb", toJson total),
    ("largest_profiled_node_hb", toJson largest),
    ("largest_profiled_node_name", toJson s!"line {line} ({largestCommand.getKind})")
  ]).compress
  return 0
