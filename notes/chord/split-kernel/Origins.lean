import Lean
open Lean

/- Diagnostic only. The correctness check covers every declaration regardless
   of which library owns it. -/
def main (args : List String) : IO Unit := do
  let file :: mods := args | throw <| IO.userError "expected file and imports"
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
  for line in ← IO.FS.lines file do
    let parts ← IO.ofExcept ((Json.parse line).bind Json.getArr?)
    let mut n := Name.anonymous
    for x in parts do
      if let .str s := x then
        n := .str n s
      else
        n := .num n (← IO.ofExcept x.getNat?)
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"no origin for {n}"
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"not a theorem {n}"
    IO.println env.header.moduleNames[idx]!
