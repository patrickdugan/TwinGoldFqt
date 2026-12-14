import Lean.CoreM
import Lean.Replay

/-! A test driver for Lean 4.35.0's Kernel.Environment.replay.
Like LeanChecker.replayFromImports, check the target's full declaration
bodies against their imports. Request the public import level used by the
compiler for module headers. No new theorems are introduced by this driver. -/
open Lean

unsafe def main (args : List String) : IO Unit := do
  let [arg, setupFile] := args | throw <| IO.userError "Pass a module and its Lake setup file"
  initSearchPath (← findSysroot)
  let moduleName := arg.toName
  let file ← findOLean moduleName
  let parts ← readModuleDataParts #[file, OLeanLevel.server.adjustFileName file,
    OLeanLevel.private.adjustFileName file]
  let some (publicData, _) := parts[0]? | throw <| IO.userError "Missing exports"
  let some (privateData, _) := parts.back? | throw <| IO.userError "Missing declarations"
  unless publicData.isModule && parts.size == 3 && privateData.constants.size > 0 do
    throw <| IO.userError "Expected a public module with three data parts and declarations"
  let imports := publicData.imports
  -- Without Lake's artifact map the loader maps even the private parts of
  -- every public dependency before selecting its import level.
  let setup ← ModuleSetup.load setupFile
  unless setup.name == moduleName && setup.isModule && !setup.importArts.isEmpty do
    throw <| IO.userError s!"Invalid Lake setup for {arg}"
  let env ← importModules imports {} (level := .exported) (trustLevel := 0)
    (arts := setup.importArts)
  let mut decls := {}
  for name in privateData.constNames, decl in privateData.constants do
    decls := decls.insert name decl
  discard <| env.toKernelEnv.replay decls
  IO.println s!"PASS {moduleName} · {privateData.constants.size} declarations replayed against imports"
