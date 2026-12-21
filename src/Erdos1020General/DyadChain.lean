import Erdos1020General.DyadOps
import Erdos1020General.SymbolBundle

/-! Compile shared products into a list of multiplications and check the factor lists. -/

namespace Erdos1020.Dyad

open Symbolic

structure Chain where
  nodes : List (Nat × Nat)
  outputs : Array Nat

structure State where
  nodes : Array (Nat × Nat) := #[]
  ids : Lookup (List Nat) Nat := {}

namespace State

def extend (s : State) : List Nat → State × Nat
  | [] => (s,0)
  | i::l =>
    match s.ids.read (i::l) with
    | some j => (s,j)
    | none =>
      let (r,j) := extend s l
      let k := r.nodes.size + 1
      (⟨r.nodes.push (i,j),r.ids.insert (i::l) k⟩,k)

end State

namespace Chain

def suggest (v : Array (List Nat)) : Chain := Id.run do
  let mut state : State := {}
  let mut ys := #[]
  for l in v do
    let (u,i) := state.extend l
    state := u
    ys := ys.push i
  return ⟨state.nodes.toList,ys⟩

def row {α : Type} (one : α) (step : Nat → α → α) (seen : Array α)
    (x : Nat × Nat) := seen.push (step x.1 (seen[x.2]?.getD one))

def run {α : Type} (one : α) (step : Nat → α → α) (c : Chain) :=
  let v := c.nodes.foldl (row one step) #[one]
  c.outputs.map (fun i => v[i]?.getD one)

def compile (v : Array (List Nat)) : Option Chain :=
  let c := suggest v
  if c.run [] List.cons = v then some c else none

def evaluate (g : Grid) (v : Nat → Ball) (c : Chain) :=
  c.run (Ball.literal 1) (fun i a => Ball.product g (v i) a)

end Chain

def factors (x : Power) :=
  List.replicate x.m 0 ++ List.replicate x.r 1 ++ List.replicate x.b 2 ++
  List.replicate x.B 3 ++ List.replicate x.bt 4 ++ List.replicate x.Bt 5 ++
  List.replicate x.g 6

structure Inputs where
  x : Ball
  y : Ball
  b : Ball
  B : Ball
  bt : Ball
  Bt : Ball
  gap : Ball

def Inputs.read (v : Inputs) : Nat → Ball
  | 0 => v.x
  | 1 => v.y
  | 2 => v.b
  | 3 => v.B
  | 4 => v.bt
  | 5 => v.Bt
  | _ => v.gap

/-- Only powers which occur in a numerator or an inverted polynomial
need to be evaluated on the current box. -/
structure Compiled where
  numerators : Linear
  denom : Linear
  powers : Chain
  denomPowers : Chain
  divisors : Chain

def compile (D : Bank) (palette : Array Frac) : Option Compiled := do
  let ps ← lines (palette.map Frac.num)
  let ds ← lines D
  let a ← Chain.compile (ps.powers.map factors)
  let b ← Chain.compile (ds.powers.map factors)
  let d ← Chain.compile (palette.map Frac.ds)
  return ⟨ps,ds,a,b,d⟩

def retrieve (vs : Array Ball) (i : Nat) := vs[i]?.getD (Ball.literal 1)
def linear (vs : Array Ball) (l : Terms Nat Int) : Ball :=
  l.foldr (fun x b => ((retrieve vs x.1).times x.2).add b) (Ball.literal 0)

def values (g : Grid) (v : Inputs) (t : Linear) (c : Chain) :=
  let vs := c.evaluate g v.read
  t.forms.map (linear vs)

def coefficients (g : Grid) (v : Inputs) (c : Compiled) :=
  let ps := values g v c.numerators c.powers
  let ds := (values g v c.denom c.denomPowers).map (Ball.inverse g)
  let factors := c.divisors.evaluate g (retrieve ds)
  Array.zipWith (Ball.product g) ps factors

#print axioms Chain.compile
#print axioms Chain.evaluate
#print axioms compile
#print axioms coefficients
end Erdos1020.Dyad
