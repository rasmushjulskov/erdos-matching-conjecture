import LeanExport.Basic
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (mods, names) := args.span (· != "--")
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
  for m in env.header.moduleNames do
    if [`Erdos1020General, `EMC].contains m.getRoot then IO.eprintln s!"local {m}"
  LeanExport.dumpEnv env (some (names.drop 1 |>.map String.toName))
