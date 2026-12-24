open Lean

def splitNameParts : Name → Array Json
  | .anonymous => #[]
  | .num p k => (splitNameParts p).push (toJson k)
  | .str p s => (splitNameParts p).push (.str s)

-- The NDJSON format has no attribute tags. Read the actual imported global
-- and scoped instance registrations, including private project entries.
#eval show CoreM Unit from do
  let env ← getEnv
  let mut names : Std.HashSet Name := {}
  for i in [:env.header.moduleNames.size] do
    for registration in Meta.instanceExtension.ext.getModuleEntries env i do
      let info := match registration with
        | .global e => e
        | .scoped _ e => e
      if let some n := info.globalName? then
        if let some (.thmInfo _) := env.find? n then
          names := names.insert n
  for mod in env.header.moduleData do
    for c in mod.constants do
      if let .thmInfo _ := c then
        if Meta.isInstanceCore env c.name then names := names.insert c.name
  for n in names.toArray do
    IO.println ("policy " ++ (Json.arr (splitNameParts n)).compress)
  for m in env.header.moduleNames do
    if [`Erdos1020General, `EMC].contains m.getRoot then IO.println s!"local {m}"
