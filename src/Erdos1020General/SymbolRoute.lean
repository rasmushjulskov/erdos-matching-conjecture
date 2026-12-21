import Erdos1020General.SymbolData

/-! A small index for identifying equal lists and polynomials. Every returned position
is checked by the arithmetic that uses it. No property of the numeric key is required. -/

namespace Erdos1020.Symbolic
variable {K α : Type}

class Bucket (K : Type) where
  code : K → Nat

namespace Bucket

def mix (p v : Nat) := (p * 1000003 + v + 1) % 67108859

def word (l : Word) : Nat := l.foldl mix 1

instance : Bucket Word := ⟨word⟩
instance : Bucket Nat := ⟨id⟩
instance : Bucket Power := ⟨fun p => p.index % 67108859⟩
instance : Bucket Frac := ⟨fun x => x.num.foldl
  (fun h a => mix (mix h (code a.1)) (a.2.natAbs*2 + if a.2 < 0 then 1 else 0)) (word x.ds)⟩

end Bucket

inductive Tree (K α : Type) where
  | empty
  | leaf (vals : List (K × α))
  | branch (l r : Tree K α)

namespace Tree

def entries : Tree K α → List (K × α) → List (K × α)
  | empty, l => l
  | leaf v, l => v ++ l
  | branch a b, l => entries a (entries b l)

variable [DecidableEq K]

def fetch (x : K) : List (K × α) → Option α
  | [] => none
  | (y,a)::l => if x = y then some a else fetch x l

def put (x : K) (z : α) : List (K × α) → List (K × α)
  | [] => [(x,z)]
  | (y,a)::l => if x = y then (x,z)::l else (y,a)::put x z l

def find (x : K) : Tree K α → Nat → Option α
  | empty, _ => none
  | leaf v, _ => fetch x v
  | branch a b, n => if n%2 = 0 then find x a (n/2) else find x b (n/2)

def set (x : K) (v : α) : Nat → Tree K α → Nat → Tree K α
  | 0, t, _ => leaf (put x v (entries t []))
  | d+1, t, n =>
    let (a,b) := match t with | branch a b => (a,b) | _ => (empty,empty)
    if n%2 = 0 then branch (set x v d a (n/2)) b
    else branch a (set x v d b (n/2))

end Tree

structure Lookup (K α : Type) where
  root : Tree K α := .empty

namespace Lookup

def toList (d : Lookup K α) := d.root.entries []

variable [Bucket K] [DecidableEq K]

def read (d : Lookup K α) (x : K) := d.root.find x (Bucket.code x)
def getD (d : Lookup K α) (x : K) (v : α) := (d.read x).getD v
def insert (d : Lookup K α) (x : K) (v : α) : Lookup K α :=
  ⟨Tree.set x v 14 d.root (Bucket.code x)⟩

def ofList (l : List (K × α)) : Lookup K α :=
  l.foldl (fun d q => d.insert q.1 q.2) {}

def trial := ofList ([(56,42),(16440,13),(56,21)] : List (Nat × Nat))

theorem collision :
    trial.getD 56 0 = 21 ∧ trial.getD 16440 0 = 13 ∧ trial.getD 32824 1 = 1 ∧
    trial.toList.length = 2 := by decide +kernel

theorem words : (ofList [([0,5],23),([4],65)] : Lookup Word Nat).getD [0,5] 0 = 23 := by
  decide +kernel

end Lookup

#print axioms Lookup.insert
#print axioms Lookup.getD
#print axioms Lookup.collision
#print axioms Lookup.words
end Erdos1020.Symbolic
