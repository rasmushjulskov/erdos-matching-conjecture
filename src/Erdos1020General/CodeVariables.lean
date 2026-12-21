import Erdos1020General.CodeParameters

/-! Include ranks and all three populations in the six-variable program. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

def ground : Term Field := .sub (.mul (.add (.atom .m) .one) (.atom .r)) .one

def sampleSize : Wire.Pop → Term Field
  | .all => ground
  | .off => .sub ground (.atom .r)
  | .tail => .sub ground (.atom .m)

def rankSize (t : Site) : Term Field := .sub (.atom .r) (.nat t.index)

def factorial (a : Term Field) : ℕ → Term Field
  | 0 => .one
  | n+1 => .mul (.sub a (.nat n)) (factorial a n)

def formula (a : Wire.Area) (z : Region) : Scalar → Term Field
  | .name k => parameter a z k
  | .rank j => rankSize j
  | .prob p j d => .div (factorial (rankSize j) d) (factorial (sampleSize p) d)

theorem sampleSize_eq (s : Wire.Vars) (p : Wire.Pop) :
    interpret s (sampleSize p) = p.count s := by cases p <;> code_refl

theorem factorial_eq (s : Wire.Vars) (t : Term Field) (n : ℕ) :
    interpret s (factorial t n) = Wire.falling (interpret s t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorial,Wire.falling,← ih]
    rfl

theorem formula_eq (s : Wire.Vars) (a : Wire.Area) (z : Region) (t : Scalar) :
    interpret s (formula a z t) = numeric s a z t := by
  cases t with
  | name k => exact parameter_ok s a z k
  | rank j => rfl
  | prob p j d =>
    change interpret s (factorial (rankSize j) d) / interpret s (factorial (sampleSize p) d)
       = Wire.falling (s.r - j.index) d / Wire.falling (p.count s) d
    rw [factorial_eq,factorial_eq,sampleSize_eq]
    rfl

theorem exact_symbol (p : Wire.Space n m r) (z : Region) (t : Scalar) :
    interpret (Wire.fromInputs (exactInputs m r)) (formula (Wire.area m r) z t) =
      original n m r z t := by
  rw [Wire.source_eq,formula_eq,scalars p]

#print axioms sampleSize_eq
#print axioms factorial_eq
#print axioms formula_eq
#print axioms exact_symbol
end Erdos1020.Slice.Traces.Moments.Code
