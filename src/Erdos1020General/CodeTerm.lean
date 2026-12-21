import Erdos1020General.WireKeys

/-! Numerical semantics for the arithmetic expressions that form each row. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

inductive Site where
  | here | prev | two
  deriving DecidableEq, Repr

def Site.index : Site → ℕ
  | .here => 0
  | .prev => 1
  | .two => 2

def Site.rank (r : ℕ) : Site → ℕ
  | .here => r
  | .prev => r-1
  | .two => r-1-1

theorem Site.rank_eq (i : Site) : i.rank r = r-i.index := by
  cases i <;> simp only [Site.rank,Site.index] <;> omega

inductive Scalar where
  | name (a : Wire.Key)
  | rank (i : Site)
  | prob (p : Wire.Pop) (i : Site) (d : ℕ)
  deriving DecidableEq, Repr

def original (n m r : ℕ) (z : Region) : Scalar → ℝ
  | .name a => Wire.original n m r z a
  | .rank i => (i.rank r : ℝ)
  | .prob p i d => inclusionProb (p.size n m r) (i.rank r) d

def numeric (s : Wire.Vars) (a : Wire.Area) (z : Region) : Scalar → ℝ
  | .name t => Wire.numeric s a z t
  | .rank i => s.r-i.index
  | .prob p i d => p.prob s i.index d

theorem scalars (p : Wire.Space n m r) :
    original n m r z = numeric (Wire.source m r) (Wire.area m r) z := by
  funext t
  have hr := p.hr
  have idx (i : Site) : i.index ≤ 2 := by cases i <;> decide
  cases t with
  | name a => exact p.numeric z a
  | rank i =>
    have h := idx i
    rw [original,numeric,i.rank_eq,Nat.cast_sub (by omega : i.index ≤ r)]
    rfl
  | prob a i d =>
    rw [original,numeric,i.rank_eq,p.prob_eq a (idx i)]

/-- A common arithmetic expression, with lookup keys of type K. -/
inductive Term (K : Type) where
  | atom (a : K)
  | arg (a : Scalar)
  | zero
  | one
  | nat (d : ℕ)
  | add (a b : Term K)
  | sub (a b : Term K)
  | mul (a b : Term K)
  | div (a b : Term K)
  | neg (a : Term K)
  | pow (a : Term K) (j : ℕ)

variable {K : Type}

def value (s : Scalar → ℝ) (v : K → ℝ) : Term K → ℝ
  | .atom a => v a
  | .arg a => s a
  | .zero => 0
  | .one => 1
  | .nat d => d
  | .add a b => value s v a + value s v b
  | .sub a b => value s v a - value s v b
  | .mul a b => value s v a * value s v b
  | .div a b => value s v a / value s v b
  | .neg a => -value s v a
  | .pow a j => (value s v a)^j

def read (z : Region) (v : Book n m r) := value (original n m r z) v.get

structure Entry where
  key : Key
  expr : Term Key
  valid : ∀ {n m r} (z : Region) (v : Book n m r),
    v.reduced.get key = read z v expr

def Entry.actual (v : Book n m r) (t : Entry) := v.get t.key

def Entry.atPoint (s : Wire.Vars) (a : Wire.Area) (z : Region)
    (v : Key → ℝ) (t : Entry) := value (numeric s a z) v t.expr

theorem entries (p : Wire.Space n m r) (v : Book n m r) :
    Entry.actual v.reduced =
      Entry.atPoint (Wire.source m r) (Wire.area m r) z v.get := by
  funext t
  rw [Entry.actual,t.valid z,read,scalars p]
  rfl

#print axioms scalars
#print axioms entries
end Erdos1020.Slice.Traces.Moments.Code
