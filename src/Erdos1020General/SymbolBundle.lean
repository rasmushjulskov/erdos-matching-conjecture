import Erdos1020General.SymbolTurn
import Erdos1020General.SymbolRoute

/-! Regroup repeated coefficients. The evaluator checks the result by unpacking it. -/

namespace Erdos1020.Symbolic

/-- A packed list of coefficient indices. A bunch groups positions within
one output column that use the same coefficient. -/
structure Bunch where
  id : Nat
  rows : List Nat
  deriving Repr

structure Layout where
  palette : Array Frac
  cols : Array (List Bunch)
  deriving Repr

abbrev Cell := Nat × Nat × Frac

def flatten (a : List (Terms Nat Frac)) : List Cell :=
  a.zipIdx.flatMap fun (line,i) => line.map fun (j,q) => (i,j,q)

def coefficient (v : Array Frac) (i : Nat) := v[i]?.getD (Frac.nat 0)

def present (v : Array Frac) (j : Nat) (b : Bunch) : List Cell :=
  b.rows.map fun i => (i,j,coefficient v b.id)

def restore (t : Layout) : List Cell :=
  t.cols.toList.zipIdx.flatMap fun (L,j) => L.flatMap (present t.palette j)

def before (a b : Cell) :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 ≤ b.2.1))

def agrees (a : List (Terms Nat Frac)) (t : Layout) :=
  decide (Sequence.sort (flatten a) before = Sequence.sort (restore t) before)

def buildLayout (n : Nat) (a : List (Terms Nat Frac)) : Layout := Id.run do
  let mut seen : Lookup Frac Nat := {}
  let mut palette := #[]
  let mut grid : Array (Lookup Nat (List Nat)) := Array.replicate n {}
  for (i,j,q) in flatten a do
    let k := seen.getD q palette.size
    if k == palette.size then
      palette := palette.push q
      seen := seen.insert q k
    grid := grid.modify j fun d => d.insert k (i::d.getD k [])
  let cols := grid.map fun entries =>
    entries.toList.map fun (k,rows) => Bunch.mk k rows
  return ⟨palette,cols⟩

def pack (n : Nat) (a : List (Terms Nat Frac)) : Option Layout :=
  let t := buildLayout n a
  if t.cols.size = n ∧ agrees a t then some t else none

/-- Store the powers shared between integer linear forms. -/
structure Linear where
  powers : Array Power
  forms : Array (Terms Nat Int)
  deriving Repr

def powerAt (v : Array Power) (i : Nat) : Power := v[i]?.getD {}

def restoreLinear (t : Linear) : Array P :=
  t.forms.map fun l => l.map fun (i,c) => (powerAt t.powers i,c)

def linearize (ps : Array P) : Linear := Id.run do
  let mut seen : Lookup Power Nat := {}
  let mut powers := #[]
  let mut out := #[]
  for p in ps do
    let mut keys := []
    for (x,c) in p do
      let i := seen.getD x powers.size
      if i == powers.size then
        powers := powers.push x
        seen := seen.insert x i
      keys := (i,c)::keys
    out := out.push keys.reverse
  return ⟨powers,out⟩

def lines (ps : Array P) : Option Linear :=
  let t := linearize ps
  if restoreLinear t = ps then some t else none

#print axioms pack
#print axioms lines
end Erdos1020.Symbolic
