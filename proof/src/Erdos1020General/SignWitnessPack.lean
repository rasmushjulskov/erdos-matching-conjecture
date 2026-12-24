import Erdos1020General.SignWitnessSparse

/-! Compact Lean literals. Digits are little-endian. Each signed digit
stores its magnitude shifted left one bit and a low sign bit. The
decoder defines the data proved about, so it needs no trusted parser. -/

namespace Erdos1020.Slice.SignWitness.Pack

def digit (bits data i : ℕ) : ℕ :=
  (data >>> (i*bits)) % (1 <<< bits)

def signed (a : ℕ) : Z :=
  if a % 2 = 0 then ⟨a/2,0⟩ else ⟨0,a/2⟩

/-- Leaves hold up to 32 entries. A fork splits at a given word index. -/
inductive Tree where
  | leaf (data : ℕ)
  | fork (index : ℕ) (left right : Tree)

def Tree.word (bits : ℕ) : Tree → ℕ → ℕ
  | .leaf x, i => digit bits x i
  | .fork k l r, i => if i < k then l.word bits i else r.word bits (i-k)

def vector (bits : ℕ) (t : Tree) (i : ℕ) := signed (t.word bits i)

def factor (bits d data : ℕ) : Factor :=
  fun i j => signed (digit bits data (i*d+j))

/-- Each column stores a 12-bit count and a sequence of row and
dictionary indices. The low 13 bits of a pair select the row. -/
def column (dict : ℕ → Z) (bits data : ℕ) : Col :=
  (List.range (data % 4096)).map fun i =>
    let pair := digit bits (data >>> 12) i
    ⟨pair % 8192,dict (pair / 8192),0⟩

def table (dict : ℕ → Z) (bits : ℕ) (a : List ℕ) : Table := a.map (column dict bits)

end Erdos1020.Slice.SignWitness.Pack
