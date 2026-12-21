import Erdos1020General.SymbolSparse

/-! Executable fractions and moment words. Inversion is restricted to a supplied table. -/

namespace Erdos1020.Symbolic
variable {K α β : Type}

/-- Each denominator is a list of positions in a fixed table. Every
entry of the table must be nonzero, including entries canceled later. -/
abbrev Bank := Array P

def entry (D : Bank) (i : Nat) := D[i]?.getD (P.literal 1)

def byFactors (D : Bank) (p : P) : List Nat → P
  | [] => p
  | i::t => byFactors D (P.mul p (entry D i)) t

/-- Factored denominator indices can repeat. -/
structure Frac where
  num : P
  ds : List Nat
  deriving DecidableEq, BEq, Repr

namespace Frac

def reduce (D : Bank) (p : P) : List Nat → Frac
  | [] => ⟨p,[]⟩
  | i::t =>
    if p.isEmpty then ⟨[],[]⟩ else
    match P.quotient p (entry D i) with
    | some a => reduce D a t
    | none =>
      let a := reduce D p t
      ⟨a.num,i::a.ds⟩

def make (D : Bank) (p : P) (t : List Nat) : Frac :=
  let a := reduce D p t
  ⟨a.num, Sequence.sort a.ds (fun i j => decide (i≤j))⟩

def separate : List Nat → List Nat → List Nat × List Nat
  | [], e => (e,[])
  | i::d, e =>
    if i ∈ e then separate d (e.erase i)
    else let v := separate d e; (v.1, i::v.2)

def numOnly (p : P) : Frac := ⟨p,[]⟩
def nat (n : Nat) := numOnly (P.literal n)
def neg (a : Frac) : Frac := ⟨P.neg a.num,a.ds⟩
def mul (D : Bank) (a b : Frac) : Frac :=
  make D (P.mul a.num b.num) (a.ds ++ b.ds)
def add (D : Bank) (a b : Frac) : Frac :=
  if a.num.isEmpty then b else if b.num.isEmpty then a else
  if a.ds = b.ds then make D (P.plus a.num b.num) a.ds else
    let x := separate a.ds b.ds
    make D (P.plus (byFactors D a.num x.1) (byFactors D b.num x.2)) (a.ds ++ x.1)

def inverse (D : Bank) (a : Frac) : Option Frac :=
  let i := D.findIdx (fun q => decide (q = a.num))
  if entry D i = a.num then some (make D (byFactors D (P.literal 1) a.ds) [i])
  else none

end Frac

abbrev Word := List Nat
abbrev Form := Terms Word Frac

def sorted (w : Word) := Sequence.sort w (fun i j => decide (i≤j))

namespace Form

def rules (D : Bank) : Rules Word Frac where
  le x y := decide (x ≤ y)
  add := Frac.add D
  zero x := x.num.isEmpty
  join x y := sorted (x++y)
  times := Frac.mul D
  opposite := Frac.neg

def fixed (x : Frac) : Form := if x.num.isEmpty then [] else [([],x)]
def atom (w : Word) : Form := [(w,Frac.nat 1)]
def plus (D : Bank) (l t : Form) := (rules D).sum l t
def prod (D : Bank) (l t : Form) := (rules D).product l t
def neg (D : Bank) (l : Form) := (rules D).minus l
def power (D : Bank) (l : Form) : Nat → Form
  | 0 => fixed (Frac.nat 1)
  | j+1 => prod D (power D l j) l

def inverse (D : Bank) : Form → Option Form
  | [([],c)] => (Frac.inverse D c).map fixed
  | _ => none

end Form

def combine (f : α → α → β) (a b : Option α) : Option β :=
  a.bind fun x => b.map (f x)

abbrev Input := Option Form

def tag (n : Nat) : Input := some (Form.fixed (Frac.nat n))

#print axioms Frac.add
#print axioms Frac.inverse
#print axioms Form.prod
end Erdos1020.Symbolic
