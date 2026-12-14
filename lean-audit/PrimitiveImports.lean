import Lean.Elab.ParseImportsFast

/-! Inventory only. Parse import headers with the pinned Lake parser. -/
open Lean System

def main (args : List String) : IO Unit := do
  let chowla :: stacks :: roots := args | throw (IO.userError "Pass the Chowla and Stacks directories")
  let mut seen : Std.HashSet String := {}
  let mut todo := if roots.isEmpty then ["LeanEval.Chowla.ChowlaDraft.ShortInterval.Statement"] else roots
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let src : FilePath ←
      if name.startsWith "LeanEval.Chowla." then
        pure (FilePath.mk chowla / String.intercalate "/" ((name.splitOn ".").drop 2))
      else if name.startsWith "Stacks" then
        pure (FilePath.mk stacks / name.replace "." "/")
      else continue
    let file := src.withExtension "lean"
    let h ← parseImports' (← IO.FS.readFile file) file.toString
    for i in h.imports do
      todo := i.module.toString :: todo
    IO.println name
