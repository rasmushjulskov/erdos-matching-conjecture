import Erdos1020General.SymbolWeights

/-! Inspect a successful run of the sparse evaluator. No proof imports this file. -/

open Erdos1020.Symbolic Erdos1020.Domains Erdos1020.Slice.Traces.Moments

namespace ReadForms

def areas : List (String × Wire.Area) :=
  [("four",.four),("grid",.grid),("x",.x),("y",.y),("corner",.corner)]
def regions : List (String × Region) :=
  [("low",.low),("high",.high),("middle",.middle),("far",.far),
   ("small",.small),("medium",.medium),("large",.large)]

def dump (p : P) := String.intercalate " " (p.map fun (x,c) =>
  s!"{x.m},{x.r},{x.b},{x.B},{x.bt},{x.Bt},{x.g},{c}")

def fraction (f : Frac) :=
  String.intercalate "," (f.ds.map toString) ++ " | " ++ dump f.num

def display (showColumns : Bool) (tag : String) (z : Region) (rows : List Line) : IO Unit := do
  let some convertedRows := rows.mapM (List.mapM convertTerm)
    | throw <| IO.userError s!"unresolved reciprocal power in {tag}"
  let some packet := pack (width z) convertedRows
    | throw <| IO.userError s!"regrouping failed in {tag}"
  let some basis := lines ((reversed Gate.bank) ++ packet.palette.map Frac.num)
    | throw <| IO.userError s!"monomial indexing failed in {tag}"
  IO.eprintln s!"{tag} powers {basis.powers.size} forms {basis.forms.size}"
  IO.println s!"BEGIN {tag} {rows.length}"
  let mut seen : Lookup Frac ℕ := {}
  let mut count := 0
  let mut n := 0
  for line in rows do
    let mut parts := #[]
    for (j,f) in line do
      let i := seen.getD f count
      if i == count then
        IO.println s!"F {i} {fraction f}"
        let some t := regular Gate.bank f
          | throw <| IO.userError "inconsistent conversion"
        IO.println s!"T {i} {fraction t}"
        seen := seen.insert f i
        count := count+1
      parts := parts.push s!"{j},{i}"
      n := n+1
    IO.println ("R " ++ String.intercalate " " parts.toList)
  if showColumns then
    for c in packet.cols do
      IO.println ("C " ++ String.intercalate " " (c.map fun x =>
        String.intercalate "," ((x.id :: x.rows).map toString)))
  IO.println s!"END {tag} {count} {n}"
  (← IO.getStdout).flush
  IO.eprintln s!"{tag} rows {rows.length} fractions {count} entries {n}"

end ReadForms
open ReadForms

def main (args : List String) : IO Unit := do
  let showColumns := args.contains "--columns"
  let args := args.filter (· != "--columns")
  for q in Gate.bank do IO.println ("GATE " ++ dump q)
  for q in reversed Gate.bank do IO.println ("TURN " ++ dump q)
  let bad := [P.plus (P.variableAt .m) (P.neg (P.literal 2)),
    P.plus (P.variableAt .r) (P.neg (P.literal 3)),
    P.plus (P.variableAt .b) (P.neg (P.variableAt .B))]
  for q in bad do
    if (Frac.inverse Gate.bank ⟨q,[]⟩).isSome then
      throw <| IO.userError "singular test accepted"
  for (a,area) in areas do
    for (r,region) in regions do
      let name := a ++ "-" ++ r
      if args.isEmpty || args.contains name then
        match presentation area region with
        | some rows => display showColumns name region rows
        | none => throw <| IO.userError s!"unresolved division or entry in {name}"
