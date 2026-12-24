import SplitWriter

/- Read a bounded set of compiled objects. Print the selected declarations
   and their transitive dependencies with the standard NDJSON writer. -/
open Lean LeanExport

def splitReadName (line : String) : IO Name := do
  let ns ← IO.ofExcept ((Json.parse line).bind Json.getArr?)
  let mut n := Name.anonymous
  for component in ns do
    if let .str s := component then n := .str n s
    else n := .num n (← IO.ofExcept component.getNat?)
  return n

def noNewInstances (data : ModuleData) (m : Name) : IO Unit := do
  if data.entries.any (fun (ext, rows) =>
        ext == Meta.instanceExtension.ext.name && !rows.isEmpty) then
    throw <| IO.userError s!"instance registration outside the frozen scope: {m}"

def main (args : List String) : IO Unit := do
  let [mods, extraFile, fullScope, cuts, targets] := args |
    throw <| IO.userError "five paths required"
  initSearchPath (← findSysroot)
  let imports ← IO.FS.lines mods
  let env ← importModules (imports.map fun m => {module := m.toName}) {}
  let mut checked : NameHashSet := {}
  for s in ← IO.FS.lines fullScope do checked := checked.insert s.toName
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if !(checked.contains m) then
      noNewInstances env.header.moduleData[i]! m
    if m.getRoot.toString == "Erdos1020General" || m.getRoot.toString == "EMC" then
      IO.eprintln s!"local {m}"
  let mut extra : NameMap ConstantInfo := {}
  for m in ← IO.FS.lines extraFile do
    let (data, _) ← readModuleData (← findOLean m.toName)
    noNewInstances data m.toName
    if data.isModule then throw <| IO.userError s!"expected plain module {m}"
    for c in data.constants do
      if c.isUnsafe then continue
      match c with
      | .thmInfo .. | .defnInfo .. | .opaqueInfo .. => pure ()
      | _ => throw <| IO.userError s!"unsupported upper declaration {c.name}"
      if extra.contains c.name || env.contains c.name then
        throw <| IO.userError s!"name clash: {c.name}"
      extra := extra.insert c.name c
    IO.eprintln s!"local {m}"
  let mut earlier : NameHashSet := {}
  for line in ← IO.FS.lines cuts do
    earlier := earlier.insert (← splitReadName line)
  let roots ← (← IO.FS.lines targets).mapM splitReadName
  let ctx : LeanExport.Context := { env, extra, earlier }
  let act : LeanExport.M Unit := do
    LeanExport.initState env
    LeanExport.dumpMetadata
    for n in roots do
      modify fun st => { st with noMDataExprs := {} }
      LeanExport.dumpConstant n
  StateT.run' (ReaderT.run act ctx) {}
