import Erdos1020General.DyadRoster

/-! Inspect a point to compare two certified upper bounds with its
unrounded rational value. This driver is not imported by the proof. -/
open Erdos1020.Dyad Erdos1020.Domains Erdos1020.Slice.Traces.Moments

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "Expected the expanded point bytes"
  let p := Spot.fixed 6 23
  let some t := setup p.area .low | throw <| IO.userError "unresolved table"
  let bytes ← IO.FS.readBinFile file
  let score := t.read p bytes
  if !score.passes then throw <| IO.userError "nonnegative or invalid score"
  let h := Binary.hints p t.ds bytes
  let w := h.weights 1 0 t.ds
  let vals := coefficients p.grid (p.make p.grid) t.compiled
  let rows := assemble p.grid 0 t.ds h t.layout vals
  IO.println s!"S {score.val} {w.size} {rows.length} {t.den}"
  for (q,i) in w.toList.zipIdx do
    if !q.safe then throw <| IO.userError "unsafe weight"
    IO.println s!"W {i} {centre (q.read 1 0)}"
  for (u,j) in rows.zipIdx do
    if !u.data.safe || !u.ok then throw <| IO.userError "unsafe column"
    IO.println s!"C {j} {Score.get t.caps j} {centre (u.data.read 1 0)} {u.err}"
