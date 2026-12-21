import Erdos1020General.DyadRoster

/-! Run every individual sign test. The hints are arbitrary byte arrays.
This file performs IO and is never imported as evidence of acceptance. -/

open Erdos1020.Dyad Erdos1020.Domains Erdos1020.Slice.Traces.Moments

namespace CheckSigns

def zone : Region → String
  | .low => "low"
  | .high => "high"
  | .middle => "middle"
  | .far => "far"
  | .small => "small"
  | .medium => "medium"
  | .large => "large"

def area : Wire.Area → String
  | .four => "four"
  | .grid => "grid"
  | .x => "x"
  | .y => "y"
  | .corner => "corner"

def spanName (p : Span) := s!"{p.a}-{p.b}-{p.c}-{p.d}"

def key : Spot → String
  | .fixed m r => s!"p-{m}-{r}"
  | .horizontal r x => s!"x-{r}-{spanName x}"
  | .vertical m y => s!"y-{m}-{spanName y}"
  | .corner x y => s!"c-{spanName x}-{spanName y}"

def display (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def units (z : Region) (a : Wire.Area) (input : System.FilePath)
    (someOnly : Bool) : IO Nat := do
  let tag := area a ++ "-" ++ zone z
  let spots := group z a
  let start ← IO.monoMsNow
  display s!"BEGIN {tag} {spots.length}"
  let some t := setup a z | throw (IO.userError s!"failed setup {tag}")
  let mut count := 0
  let mut smallest : Option (Int × String) := none
  let mut previous := start
  for p in spots do
    let path := input / zone z / key p
    if someOnly && !(← path.pathExists) then continue
    let bytes ← IO.FS.readBinFile path
    let s := t.read p bytes
    if !s.passes then
      throw (IO.userError s!"failed {tag} {key p} {repr s}")
    count := count + 1
    let val := -s.val
    if smallest.all (fun e => val < e.1) then smallest := some (val,key p)
    let clock ← IO.monoMsNow
    if previous+60000 < clock then
      IO.eprintln s!"{tag} {count}/{spots.length} at {clock-start}ms"
      previous := clock
  if !someOnly && count != spots.length then throw (IO.userError s!"incomplete {tag}")
  let some (v,name) := smallest | throw (IO.userError s!"empty {tag}")
  let den : Int := (t.den:Int) * 2^304
  let f := (v*10^15) / den
  let total := (← IO.monoMsNow)-start
  display s!"PASS {tag} {count} minimum {v}/{den} lower {f}e-15 {name} {total}ms"
  return count

def pathKey (z : Region) (p : Spot) := zone z ++ "/" ++ key p

/-- Load the entire function first, then evaluate the exact premise of the theorem.
The default value makes the function total on unused parameters. -/
def direct (input : System.FilePath) : IO Unit := do
  let mut bytes : Std.HashMap String ByteArray := {}
  for z in zones do
    for a in areas do
      for p in group z a do
        let name := pathKey z p
        if bytes.contains name then throw (IO.userError s!"duplicate {name}")
        bytes := bytes.insert name (← IO.FS.readBinFile (input / name))
  if bytes.size != 6061 then throw (IO.userError "incomplete witness")
  display s!"BEGIN verify {bytes.size} keys"
  let w := fun z p => bytes.getD (pathKey z p) ByteArray.empty
  if !verify w then throw (IO.userError "verify rejected this witness")
  display "PASS verify w = true"

end CheckSigns
open CheckSigns

def main (args : List String) : IO Unit := do
  let input :: opts := args | throw (IO.userError "expected path")
  if opts == ["--direct"] then return ← direct input
  for o in opts do
    if o.startsWith "--" && o != "--list" && o != "--sample" then
      throw (IO.userError s!"unknown or incompatible option {o}")
  let list := opts.contains "--list"
  let someOnly := opts.contains "--sample"
  let tags := opts.filter (fun t => !t.startsWith "--")
  let mut count := 0
  let mut seen := 0
  for z in zones do
    for a in areas do
      let tag := area a ++ "-" ++ zone z
      if tags.isEmpty || tags.contains tag then
        seen := seen + 1
        if list then
          for p in group z a do
            IO.println s!"{tag} {zone z}/{key p}"
            count := count + 1
        else
          count := count + (← units z a input someOnly)
  if !tags.isEmpty && tags.length != seen then throw (IO.userError "unmatched group")
  if tags.isEmpty && !someOnly && count != 6061 then throw (IO.userError "incorrect count")
  if !list then display s!"PASS {seen} groups {count} strict signs"
