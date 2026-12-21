import Erdos1020General.DyadSpot

/-! Convert binary hints to integers. Soundness holds for every possible output of the conversion. -/

namespace Erdos1020.Dyad

namespace Binary

/-- The first byte is the reparametrization ratio in sixteenths.
The remaining bytes are little-endian pairs of sign/exponent and mantissa. -/
def byte (a : ByteArray) (i : Nat) : Nat := (a[i]?.getD 0).toNat

def mantissa (a : ByteArray) (i : Nat) : Nat :=
  byte a i + 256*(byte a (i+1) + 256*(byte a (i+2) + 256*(byte a (i+3) +
    256*(byte a (i+4) + 256*(byte a (i+5) + 256*(byte a (i+6)%16))))))

def rounded (n shift : Nat) : Nat :=
  if shift = 0 then n else
  let q := n >>> shift
  let r := n - (q <<< shift)
  let h := 1 <<< (shift-1)
  if h < r ∨ (r = h ∧ q%2 = 1) then q+1 else q

def integer (a : ByteArray) (k x b scale : Nat) : Int :=
  let i := 1+8*k
  let m := byte a (i+7)
  let e := byte a (i+6)/16 + 16*(m%128)
  let v := mantissa a i + if e = 0 then 0 else 2^52
  let n := v*scale
  let p := max e 1 + b
  let q := 1075 + 4*x
  let ans := if p < q then rounded n (q-p) else n <<< (p-q)
  if m < 128 then ans else -(ans:Int)

structure Index where
  key : Nat
  x : Nat
  scale : Nat

def positions (ratio s d : Nat) : List Index :=
  if s = 1 then
    (List.range (d+1)).map fun i => ⟨i,i,ratio^i⟩
  else
    (List.range (d+1)).flatMap fun i =>
      (List.range (i+1)).map fun j => ⟨(i-j)*s+j,i-j,ratio^(i-j)⟩

def row (a : ByteArray) (pos : List Index) (k n b : Nat) : Digits :=
  pos.zipIdx.filterMap fun (p,i) =>
    let v := integer a (k+n*i) p.x b p.scale
    if v = 0 then none else some (p.key,v)

def blocks (a : ByteArray) (pos : List Index) (k : Nat) :
    List Nat → List (Array Digits)
  | [] => []
  | n::ds =>
    let matrix := (List.range (n*n)).toArray.map fun i => row a pos (k+i) (n*n) 56
    matrix :: blocks a pos (k+n*n*pos.length) ds

def words (ds : List Nat) := 6 + (ds.map fun n => n*n).sum

def extent (p : Spot) (ds : List Nat) :=
  1+8*(positions 16 p.grid.step p.factors).length * words ds

def hints (p : Spot) (ds : List Nat) (a : ByteArray) : Hints :=
  let pos := positions (byte a 0) p.grid.step p.factors
  let free := (List.range 6).toArray.map fun i => row a pos (i*pos.length) 1 112
  ⟨free,blocks a pos (6*pos.length) ds⟩

end Binary

#print axioms Binary.integer
#print axioms Binary.positions
#print axioms Binary.hints
end Erdos1020.Dyad
