import Erdos1020General.PocketResolve

/-! Specialize the verified row program to a fixed parameter pair before collecting words. -/

namespace Erdos1020.Pocket.Fast

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

abbrev Row := Terms Word ℚ
abbrev Maybe := Option Row

def atField (m r : ℕ) : Code.Field → ℚ
  | .m => m
  | .r => r
  | .b => weight (m+1) r
  | .B => weight m r
  | .bt => weight (m+1) (r-1)
  | .Bt => weight m (r-1)

def number (v : K → ℚ) : Term K → ℚ
  | .atom a => v a
  | .arg _ => 0
  | .zero => 0
  | .one => 1
  | .nat n => n
  | .add a b => number v a + number v b
  | .sub a b => number v a - number v b
  | .mul a b => number v a * number v b
  | .div a b => number v a / number v b
  | .neg a => -number v a
  | .pow a d => number v a ^ d

def arguments (m r : ℕ) (z : Region) (t : Scalar) :=
  number (atField m r) (formula (Wire.area m r) z t)

def rules : Rules Word ℚ where
  le x y := decide (x ≤ y)
  add := (·+·)
  zero x := decide (x = 0)
  join x y := sorted (x++y)
  times := (·*·)
  opposite := Neg.neg

def fixed (x : ℚ) : Row := if x = 0 then [] else [([],x)]
def atom (w : Word) : Row := [(w,1)]
def plus := rules.sum
def mul := rules.product
def neg := rules.minus
def pow (a : Row) : ℕ → Row
  | 0 => fixed 1
  | n+1 => mul (pow a n) a

def inverse : Row → Maybe
  | [] => some []
  | [([],v)] => some (fixed v⁻¹)
  | _ => none

def ops (m r : ℕ) (z : Region) : Tape.Ops Maybe where
  input i := some (atom [i])
  arg i := some (fixed (arguments m r z i))
  zero := some []
  one := some (fixed 1)
  nat n := some (fixed n)
  add := combine plus
  sub x y := combine plus x (y.map neg)
  mul := combine mul
  div x y := combine mul x (y.bind inverse)
  neg x := x.map neg
  pow x n := x.map fun p => pow p n

def col (m : ℕ) (z : Region) (i : ℕ) :=
  some (atom (sorted (wordAt (m+1) z i)))

def rows (m r : ℕ) (z : Region) :=
  Tape.matrix (ops m r z) (col m z) m r z

#print axioms arguments
#print axioms rows
end Erdos1020.Pocket.Fast
