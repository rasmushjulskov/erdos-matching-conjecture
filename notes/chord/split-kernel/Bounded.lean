import SplitWriter
open Lean LeanExport

/-- Name components retain their types even in the file of proposed cuts. -/
def parseName (line : String) : IO Name := do
  let parts ← IO.ofExcept ((Json.parse line).bind Json.getArr?)
  let mut n := Name.anonymous
  for x in parts do
    if let .str s := x then
      n := .str n s
    else
      n := .num n (← IO.ofExcept x.getNat?)
  return n

/-- Loading the tiny upper modules separately keeps the thousands of proofs below
    the boundary out of this process. Never use these data to build a Lean proof. -/
def readUpper (file : String) (env : Environment) : IO (NameMap ConstantInfo) := do
  let mut entries : NameMap ConstantInfo := {}
  for mod in ← IO.FS.lines file do
    let (data, _) ← readModuleData (← findOLean mod.toName)
    if data.isModule then throw <| IO.userError s!"not a legacy upper module: {mod}"
    for c in data.constants do
      if c.isUnsafe then continue
      match c with
      | .thmInfo .. | .defnInfo .. | .opaqueInfo .. => pure ()
      | _ => throw <| IO.userError s!"unsupported upper declaration {c.name}"
      if entries.contains c.name || env.contains c.name then
        throw <| IO.userError s!"name clash: {c.name}"
      entries := entries.insert c.name c
    IO.eprintln s!"local {mod}"
  return entries

def main (args : List String) : IO Unit := do
  let cuts :: extraFile :: rest := args | throw <| IO.userError "expected cuts and extra modules"
  initSearchPath (← findSysroot)
  let (mods, names) := rest.span (· != "--")
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
  for m in env.header.moduleNames do
    if [`Erdos1020General, `EMC].contains m.getRoot then IO.eprintln s!"local {m}"
  let extra ← readUpper extraFile env
  let mut earlier : NameHashSet := {}
  for line in ← IO.FS.lines cuts do
    earlier := earlier.insert (← parseName line)
  let ctx : LeanExport.Context := { env, extra, earlier }
  let act : LeanExport.M Unit := do
    LeanExport.initState env
    LeanExport.dumpMetadata
    for c in names.drop 1 do
      modify fun st => { st with noMDataExprs := {} }
      LeanExport.dumpConstant c.toName
  StateT.run' (ReaderT.run act ctx) {}
