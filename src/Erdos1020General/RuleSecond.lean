import Erdos1020General.RuleBase

/-! Recover the two disjoint forms and their pairwise products from the field moments. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def baseKind : Fin 2 → Tag := ![.g,.w]

namespace Book
variable (v : Book n m r)

def baseField (i j : Fin 2) :=
  let tag := baseKind j
  if i = 0 then
    (lowWeight (m+1) r * (v.field tag .U [] - v.offset*v.raw tag []) -
       lowWeight m r * v.field tag .J []) / upWeight m r
  else v.field tag .J []

def again :=
  (lowWeight (m+1) r * v.square .p .U .J - lowWeight m r * v.square .p .J .J)/upWeight m r

def twice :=
  (lowWeight (m+1) r ^ 2 * (v.square .p .U .U - v.offset^2) -
    2*upWeight m r*lowWeight m r*v.again - lowWeight m r ^ 2 * v.square .p .J .J) /
    upWeight m r ^ 2

def baseSquare : Array2 2 :=
  ![![v.twice,v.again],![v.again,v.square .p .J .J]]

def baseW (i j : Fin 2) := v.baseField i j - v.baseL i j
def baseZ (i j : Fin 2) := v.baseSquare i j - v.baseL i j

end Book

theorem row_active (u : Setup n m r) (j : Fin 2) :
    u.row (baseKind j) [] = active r u.G u.H j := by
  fin_cases j
  · exact (row_one u).2.1
  exact (row_one u).2.2.1

theorem Admissible.baseField (h : Admissible u z) (i j : Fin 2) :
    u.book.baseField i j = ip r (D r (active r u.G u.H i)) (active r u.G u.H j) := by
  simp only [Book.baseField,row_field,row_mean,row_active,Charge.value,h.read_offset]
  fin_cases i
  · exact (h.frame.field_upper u.G u.H (active r u.G u.H j)).symm
  rw [second_eq h.frame.within.le]
  rfl

theorem field_pair (u : Setup n m r) (a b : Charge) :
    u.book.square .p a b = ip r (a.value m r u.G u.H) (b.value m r u.G u.H) := by
  rw [read_square]
  simp only [Tag.value,one_mul]
  exact JointAvg.upper _ _

theorem Admissible.again (h : Admissible u z) : u.book.again =
    ip r (D r (ind u.G)) (secondField r u.H) := by
  simp only [Book.again,field_pair,Charge.value]
  exact (h.frame.field_mixed _ _).symm

theorem Admissible.twice (h : Admissible u z) : u.book.twice =
    ip r (D r (ind u.G)) (D r (ind u.G)) := by
  simp only [Book.twice,field_pair,Charge.value,h.again,h.read_offset]
  exact (h.frame.field_square _ _).symm

theorem Admissible.baseSquare (h : Admissible u z) :
    u.book.baseSquare = fun i j =>
      ip r (D r (active r u.G u.H i)) (D r (active r u.G u.H j)) := by
  simp only [Book.baseSquare,h.again,h.twice,field_pair,Charge.value,second_eq h.frame.within.le]
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact comm _ _ _

theorem Admissible.baseW (h : Admissible u z) :
    u.book.baseW = W r (active r u.G u.H) := by
  ext i j
  rw [Book.baseW,h.baseField,h.baseL,W]

theorem Admissible.baseZ (h : Admissible u z) :
    u.book.baseZ = Z r (active r u.G u.H) := by
  ext i j
  rw [Book.baseZ,h.baseSquare,h.baseL,Z]

theorem Admissible.baseBand (h : Admissible u z) :
    MatrixBand (lo r (n-r)) (hi r (n-r)) u.book.baseR u.book.baseW u.book.baseZ := by
  rw [h.baseR,h.baseW,h.baseZ]
  exact h.frame.base_band h.line.toPair

#print axioms Admissible.baseField
#print axioms Admissible.baseSquare
#print axioms Admissible.baseBand
end Erdos1020.Slice.Traces.Moments
