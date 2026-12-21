import Erdos1020General.DyadChain

/-! Form the six free weights and all triangular Gram weights from arbitrary integer lists. -/

namespace Erdos1020.Dyad

/-- Matrix entries are supplied in row-major order. Missing entries mean zero. -/
structure Hints where
  free : Array Digits
  matrices : List (Array Digits)

namespace Hints

def digit (s d : Nat) (l : Digits) :=
  Packed.fromDigits (l.filter fun x => decide (degree s x.1 ≤ d))

def read (r : Array Packed) (i : Nat) := r[i]?.getD Packed.zero

def dot (r : Array Packed) (n i j : Nat) : Packed :=
  (List.range n).foldr
    (fun k a => ((read r (i*n+k)).mul (read r (j*n+k))).add a) Packed.zero

def weight (r : Array Packed) (n i j : Nat) :=
  let v := dot r n i j
  if j < i then v.times 2 else v

def lower (r : Array Packed) (n b : Nat) :=
  (List.range b).flatMap fun i => (List.range (i+1)).map (weight r n i)

def blocks (s d : Nat) : List Nat → List (Array Digits) → List Packed
  | [],_ => []
  | n::l,rs =>
    let entries := (rs.headD #[]).map (digit s d)
    lower entries n n ++ blocks s d l rs.tail

def weights (s d : Nat) (ds : List Nat) (h : Hints) :=
  ((List.range 6).map (fun i => digit s d (h.free[i]?.getD [])) ++
    blocks s d ds h.matrices).toArray

end Hints

/-- The extra norm avoids charging for cancellation lost in the Gram product. -/
structure Mass where
  p : Packed
  bound : Nat
  deriving Repr

namespace Mass

def weigh (s d : Nat) (a : Packed) : Mass :=
  ⟨a, if a.safe then size (a.read s d) else a.bound⟩

def zero : Mass := ⟨Packed.zero,0⟩

def add (a b : Mass) : Mass := ⟨a.p.add b.p,a.bound+b.bound⟩

def read (r : Array Mass) (i : Nat) := r[i]?.getD zero

def collect (r : Array Mass) (l : List Nat) :=
  l.foldr (fun i a => (read r i).add a) zero

def times (a : Mass) (b : Ball) : Ball :=
  ⟨a.p.mul b.data, a.bound*b.err,b.ok⟩

end Mass

open Symbolic

def column (w : Array Mass) (vals : Array Ball) (l : List Bunch) : Ball :=
  l.foldr (fun b a => ((Mass.collect w b.rows).times
    (vals[b.id]?.getD (Ball.literal 0))).add a) (Ball.literal 0)

def assemble (g : Grid) (d : Nat) (ds : List Nat) (h : Hints)
    (l : Layout) (vals : Array Ball) : List Ball :=
  let weights := (h.weights g.step d ds).map (Mass.weigh g.step (d+d))
  l.cols.toList.map (column weights vals)

#print axioms Hints.weights
#print axioms Mass.weigh
#print axioms column
#print axioms assemble
end Erdos1020.Dyad
