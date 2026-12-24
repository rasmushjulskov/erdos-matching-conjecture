import Lean

/- A second traversal, for planning and checking coverage only. No replacement
   axioms are installed in Lean. In leaf mode the only inputs are the local
   generated modules, so external names are emitted as requests to the base. -/
open Lean

def parts : Name → Array Json
  | .anonymous => #[]
  | .num p k => (parts p).push (toJson k)
  | .str p s => (parts p).push (.str s)

def namesIn (file : String) : IO (Array Name) := do
  let mut result := #[]
  for line in ← IO.FS.lines file do
    let ns ← IO.ofExcept ((Json.parse line).bind Json.getArr?)
    let mut n := Name.anonymous
    for component in ns do
      if let .str s := component then
        n := .str n s
      else
        n := .num n (← IO.ofExcept component.getNat?)
    result := result.push n
  return result

def entry (kind : String) (n : Name) : IO Unit :=
  IO.println (Json.arr #[.str kind, .arr (parts n)]).compress

-- Independent modules may generate the same equation or simp lemma.
-- Compare proof terms as well as what Lean compares in subsumesInfo.
def sameTheorem (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo x, .thmInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
    x.all == y.all && x.value == y.value
  | _, _ => false

def helper (n : Name) : Bool :=
  (`Erdos1020.Dyad).isPrefixOf n || (`Erdos1020.Symbolic).isPrefixOf n

def traceNames (env : Option Environment) (extra : Std.HashMap Name ConstantInfo)
    (roots : Array Name) (cuts collisions : NameHashSet) : IO Unit := do
  let mut recs : NameMap NameSet := {}
  if let some e := env then
    for (_, c) in e.constants do
      if let .recInfo r := c then
        for n in r.all do
          recs := recs.insert n ((recs.getD n {}).insert r.name)
  let mut done : NameHashSet := {}
  let mut work := roots
  while let some n := work.back? do
    work := work.pop
    if done.contains n then continue
    done := done.insert n
    if collisions.contains n then throw <| IO.userError s!"reachable duplicate {n}"
    if cuts.contains n then
      entry "boundary" n
      continue
    let some c := extra[n]? <|> (env.bind (·.find? n)) | do
      entry "external" n
      continue
    if c.isUnsafe then throw <| IO.userError s!"unsafe input {n}"
    let kind := match c with
      | .thmInfo _ => "thm"
      | .defnInfo _ => "def"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .quotInfo _ => "quot"
      | _ => "inductive"
    entry kind n
    work := work ++ c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := true) then
      work := work ++ v.getUsedConstants
    match c with
    | .inductInfo val =>
      for i in val.all do
        work := work.push i
        for r in recs.getD i {} do work := work.push r
      for ctor in val.ctors do work := work.push ctor
    | .ctorInfo val => work := work.push val.induct
    | .recInfo val =>
      for i in val.all do work := work.push i
      for r in val.rules do work := work ++ r.rhs.getUsedConstants
    | .quotInfo _ => work := work.push ``Eq
    | _ => pure ()

def main (args : List String) : IO Unit := do
  let [mods, overlay, roots, cuts, providers, delegated] := args |
    throw <| IO.userError "expected six paths"
  initSearchPath (← findSysroot)
  let imports ← IO.FS.lines mods
  let mut env : Option Environment := none
  if !imports.isEmpty then
    let e ← importModules (imports.map fun m => { module := m.toName }) {}
    for m in e.header.moduleNames do
      if [`Erdos1020General, `EMC].contains m.getRoot then IO.eprintln s!"local {m}"
    env := some e
  let mut extra : Std.HashMap Name ConstantInfo := {}
  let mut collisions : NameHashSet := {}
  for mod in ← IO.FS.lines overlay do
    let (data, _) ← readModuleData (← findOLean mod.toName)
    if data.isModule then throw <| IO.userError s!"unknown representation {mod}"
    for c in data.constants do
      if c.isUnsafe then continue
      match c with
      | .thmInfo .. | .defnInfo .. | .opaqueInfo .. => pure ()
      | _ => throw <| IO.userError s!"unexpected generated declaration {c.name}"
      if env.isNone && helper c.name then
        let .thmInfo _ := c | throw <| IO.userError s!"expected equation theorem {c.name}"
        IO.println (Json.arr #[.str "helper", .arr (parts c.name), .str mod]).compress
        continue
      if extra.contains c.name || env.any (·.contains c.name) then
        -- Different modules may independently generate the same unused
        -- equation lemma. Refuse to select any of its copies for this walk.
        if !collisions.contains c.name then IO.eprintln s!"unselected duplicate {c.name}"
        collisions := collisions.insert c.name
        continue
      extra := extra.insert c.name c
    IO.eprintln s!"local {mod}"
  let mut requested : NameHashSet := {}
  for n in ← namesIn delegated do requested := requested.insert n
  for m in ← IO.FS.lines providers do
    let (data, _) ← readModuleData (← findOLean m.toName)
    if data.isModule then throw <| IO.userError s!"unexpected helper source {m}"
    for c in data.constants do
      if !requested.contains c.name then continue
      let .thmInfo _ := c | throw <| IO.userError s!"expected shared theorem {c.name}"
      if let some prev := extra[c.name]? <|> (env.bind (·.find? c.name)) then
        unless sameTheorem prev c do
          throw <| IO.userError s!"different declarations for {c.name} in {m}"
      else
        extra := extra.insert c.name c
      IO.println (Json.arr #[.str "verified", .arr (parts c.name), .str m]).compress
    IO.eprintln s!"local {m}"
  let mut boundary : NameHashSet := {}
  for n in ← namesIn cuts do boundary := boundary.insert n
  traceNames env extra (← namesIn roots) boundary collisions
