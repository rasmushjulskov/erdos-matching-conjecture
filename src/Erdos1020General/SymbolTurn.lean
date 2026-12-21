import Erdos1020General.SymbolData

/-! Reverse homogeneous powers, expanding the upper weight only when necessary. -/

namespace Erdos1020.Symbolic

structure Degree where
  m : Nat := 0
  r : Nat := 0
  deriving Repr, DecidableEq

namespace Degree

def add (a b : Degree) : Degree := ⟨a.m+b.m,a.r+b.r⟩
def minus (a b : Degree) : Degree := ⟨a.m-b.m,a.r-b.r⟩
def ex (a : Degree) : Power := {m := a.m, r := a.r}

def degree : P → Degree
  | [] => {}
  | (x,_)::t =>
    let d := degree t
    ⟨max d.m x.m,max d.r x.r⟩

def total (D : Bank) : List Nat → Degree
  | [] => {}
  | i::t => (degree (entry D i)).add (total D t)

def swap (d : Degree) (x : Power) : Power := {x with m := d.m-x.m, r := d.r-x.r}

def turn (d : Degree) (p : P) : P :=
  p.map fun (x,v) => (d.swap x,v)

def ground (p : P) := turn (degree p) p

def upper : P := [({m := 1,g := 1},1), ({b := 1},1)]

def replace (x : Power) (v : Int) : P :=
  P.mul [({x with B := 0},v)] (P.power upper x.B)

def expand (p : P) : P :=
  p.foldr (fun a l => P.plus (replace a.1 a.2) l) []

def align (d : Degree) (p : P) : Option P :=
  let v := (degree p).minus d
  if v = {} then some (turn d p)
  else P.quotient (expand (turn (d.add v) p)) [(v.ex,1)]

end Degree

def reversed (D : Bank) := D.map Degree.ground

def regular (D : Bank) (a : Frac) : Option Frac :=
  ((Degree.total D a.ds).align a.num).map fun p => ⟨p,a.ds⟩

#print axioms Degree.align
#print axioms regular
end Erdos1020.Symbolic
