import Lean

/- Plan the static part of the proof in dependency order, reading actual objects.
   Names are component arrays. No declaration is installed or granted proof credit. -/
open Lean

def parts : Name → Array Json
  | .anonymous => #[]
  | .num p k => (parts p).push (toJson k)
  | .str p s => (parts p).push (.str s)

def readName (line : String) : IO Name := do
  let ns ← IO.ofExcept ((Json.parse line).bind Json.getArr?)
  let mut n := Name.anonymous
  for x in ns do
    if let .str s := x then n := .str n s
    else n := .num n (← IO.ofExcept x.getNat?)
  return n

def group (m : String) : Nat :=
  if !m.startsWith "Erdos1020General." && !m.startsWith "EMC." then 0
  else if m.startsWith "Erdos1020General.SignWitnessDyadP" then 3
  else if m.startsWith "Erdos1020General.SignWitnessDyadShared" then 2
  else if m.startsWith "Erdos1020General.SignWitnessDyad" then 4
  else if m.startsWith "Erdos1020General.SignWitness" then 2
  else if m.startsWith "Erdos1020General.Stamp" then 5
  else 1

def showOne (n : Name) (m : String) : IO Unit := do
  IO.println (Json.arr #[.str m, .arr (parts n)]).compress

def main (args : List String) : IO Unit := do
  let [file, modules, overlay, providers, delegated] := args |
    throw <| IO.userError "expected inputs"
  initSearchPath (← findSysroot)
  let mods ← IO.FS.lines modules
  let env ← importModules (mods.map fun m => {module := m.toName}) {}
  let mut ids : Std.HashMap Name String := {}
  let mut wanted : Std.HashSet Name := {}
  for line in ← IO.FS.lines file do
    wanted := wanted.insert (← readName line)
  let mut fallback : Std.HashMap Name ConstantInfo := {}
  let mut requested : Std.HashSet Name := {}
  for line in ← IO.FS.lines delegated do requested := requested.insert (← readName line)
  for mod in ← IO.FS.lines providers do
    let (data, _) ← readModuleData (← findOLean mod.toName)
    for c in data.constants do
      if !requested.contains c.name then continue
      if (env.find? c.name).isNone && !fallback.contains c.name then
        fallback := fallback.insert c.name c
        ids := ids.insert c.name mod
    IO.eprintln s!"local {mod}"
  let mut upper : Std.HashSet Name := {}
  for mod in ← IO.FS.lines overlay do
    let (data, _) ← readModuleData (← findOLean mod.toName)
    if data.isModule then throw <| IO.userError s!"unexpected module {mod}"
    for c in data.constants do
      if !wanted.contains c.name then continue
      if upper.contains c.name || env.contains c.name then
        throw <| IO.userError s!"duplicate in upper graph {c.name}"
      upper := upper.insert c.name
      showOne c.name mod
    IO.eprintln s!"local {mod}"
  let mut q : Array (Array Name) := Array.replicate 6 #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if [`Erdos1020General, `EMC].contains m.getRoot then IO.eprintln s!"local {m}"
    let m := toString m
    let g := group m
    for n in env.header.moduleData[i]!.constNames do
      if wanted.contains n && !ids.contains n then
        ids := ids.insert n m
        q := q.modify g (·.push n)
  for n in requested do
    if fallback.contains n then q := q.modify 2 (·.push n)
  let mut recs : NameMap NameSet := {}
  for (_, c) in env.constants do
    if let .recInfo r := c then
      for n in r.all do recs := recs.insert n ((recs.getD n {}).insert r.name)
  let mut done : Std.HashSet Name := {}
  for bucket in q do
    for r in bucket do
      let mut stack := #[(r, false)]
      while let some (n, ready) := stack.back? do
        stack := stack.pop
        if ready then
          let some mod := ids[n]? | throw <| IO.userError s!"no module for {n}"
          showOne n mod
          continue
        if done.contains n then continue
        done := done.insert n
        let some c := env.find? n <|> fallback[n]? |
          throw <| IO.userError s!"unresolved {n}"
        if let .thmInfo _ := c then
          if !wanted.contains n then throw <| IO.userError s!"unexpected proof {n}"
          stack := stack.push (n, true)
        let mut deps := c.type.getUsedConstants
        if let some v := c.value? (allowOpaque := true) then deps := deps ++ v.getUsedConstants
        match c with
        | .inductInfo val =>
          for i in val.all do
            deps := deps.push i
            for b in recs.getD i {} do deps := deps.push b
          for ctor in val.ctors do deps := deps.push ctor
        | .ctorInfo val => deps := deps.push val.induct
        | .recInfo val =>
          for i in val.all do deps := deps.push i
          for rule in val.rules do deps := deps ++ rule.rhs.getUsedConstants
        | .quotInfo _ => deps := deps.push ``Eq
        | _ => pure ()
        for d in deps.reverse do stack := stack.push (d, false)
  for n in wanted do
    if !done.contains n && !upper.contains n then
      throw <| IO.userError s!"missing static theorem {n}"
