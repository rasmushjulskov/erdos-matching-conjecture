import Std

/-! Signed integer packing for exact polynomial sums and products. -/

namespace Erdos1020.Dyad

def bits : Nat := 448
def half : Nat := 2^(bits-1)
def base : Nat := 2^bits

def precision : Nat := 192
def unit : Nat := 2^precision

/-- The extra variable uses exponent i % step. A line has step one. -/
structure Grid where
  step : Nat
  order : Nat
  deriving Repr, DecidableEq

def degree (s i : Nat) := i/s+i%s

abbrev Digits := List (Nat × Int)

def code : Digits → Int
  | [] => 0
  | (i,x)::l => (x <<< (bits*i)) + code l

def size : Digits → Nat
  | [] => 0
  | (_,x)::l => x.natAbs + size l

def centre : Digits → Int
  | [] => 0
  | (i,x)::l => (if i=0 then x else 0) + centre l

def rest : Digits → Digits
  | [] => []
  | (0,_)::l => rest l
  | (i+1,x)::l => (i,x)::rest l

def upperPart (z : Int) := (z+(half:Int)) >>> bits
def lowerPart (z : Int) := z - (upperPart z <<< bits)

def digits (z : Int) (i : Nat) : Nat → Digits
  | 0 => []
  | n+1 =>
    if z = 0 then [] else
    let y := upperPart z
    let x := z - (y <<< bits)
    let t := digits y (i+1) n
    if x = 0 then t else (i,x)::t

def highPart (z : Int) (n : Nat) :=
  (z + ((half:Int) <<< (bits*(n-1)))) >>> (bits*n)

/-- Divide the digit range in half to avoid repeatedly shifting a long integer. -/
def chunks (z : Int) (i n : Nat) : Nat → Digits
  | 0 => digits z i n
  | k+1 =>
    if z = 0 then [] else if n ≤ 1 then [(i,z)] else
    let m := n / 2
    let y := highPart z m
    let x := z - (y <<< (bits*m))
    chunks x i m k ++ chunks y (i+m) (n-m) k

/-- A bound for the sum of absolute coefficients is stored separately.
It is allowed to be loose until signed digits need to be extracted. -/
structure Packed where
  z : Int
  bound : Nat
  deriving Repr, DecidableEq

namespace Packed

def fromDigits (l : Digits) : Packed := ⟨code l,size l⟩
def atom (i : Nat) (v : Int) : Packed := ⟨v <<< (bits*i), v.natAbs⟩
def scalar (v : Int) : Packed := ⟨v,v.natAbs⟩
def zero : Packed := ⟨0,0⟩
def add (a b : Packed) : Packed := ⟨a.z+b.z,a.bound+b.bound⟩
def neg (a : Packed) : Packed := ⟨-a.z,a.bound⟩
def mul (a b : Packed) : Packed := ⟨a.z*b.z,a.bound*b.bound⟩
def times (a : Packed) (c : Int) : Packed := ⟨a.z*c,a.bound*c.natAbs⟩
def safe (a : Packed) := decide (a.bound < half)
def read (s d : Nat) (a : Packed) := chunks a.z 0 (d*s+1) 8

end Packed

structure Ball where
  data : Packed
  err : Nat
  ok : Bool := true
  deriving Repr

namespace Ball

def reject : Ball := ⟨Packed.zero,0,false⟩
def raw (i : Nat) (x : Int) : Ball := ⟨Packed.atom i x,0,true⟩
def literal (n : Nat) : Ball := ⟨Packed.scalar ((n:Int) <<< precision),0,true⟩
def add (a b : Ball) : Ball := ⟨a.data.add b.data,a.err+b.err,a.ok && b.ok⟩
def neg (a : Ball) : Ball := ⟨a.data.neg,a.err,a.ok⟩
def sub (a b : Ball) := add a b.neg
def times (a : Ball) (c : Int) : Ball := ⟨a.data.times c,a.err*c.natAbs,a.ok⟩
def widen (a : Ball) (n : Nat) : Ball := ⟨a.data,a.err+n,a.ok⟩

end Ball

#print axioms digits
#print axioms chunks
#print axioms Packed.read
#print axioms Ball.times
end Erdos1020.Dyad
