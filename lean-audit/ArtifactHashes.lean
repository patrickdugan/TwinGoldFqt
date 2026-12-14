import Lake.Build.Trace

/-! Check each download with the pinned Lake implementation before running leantar. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Expected a batch of Lake artifacts")
  for path in args do
    let some name := (System.FilePath.mk path).fileStem
      | throw (IO.userError s!"Invalid artifact name {path}")
    let hash ← Lake.computeBinFileHash path
    unless hash.hex == name do throw (IO.userError s!"Artifact hash mismatch for {path}")
