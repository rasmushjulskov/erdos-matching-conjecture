import Lean
open Lean

/- Only the ordered project imports of each object are needed to recompute its key.
   Read the primary olean with Lean's own deserializer. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected paths file"
  for path in ← IO.FS.lines file do
    let (data, _) ← readModuleData path
    let names := data.imports.map (·.module) |>.filter fun m =>
      m.getRoot == `EMC || m.getRoot == `Erdos1020General
    IO.println (toJson (names.map toString)).compress
