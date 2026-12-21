import Erdos1020General.RuleCenter

/-! The linear count projection and covariances for the two count indicators. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def frequency (m r : ℕ) (i : Fin 2) :=
  if i = 0 then failure (m+1) r else lowerFail (m+1) r

def countVar (n m r : ℕ) :=
  markScale n m r*(1-1/(r:ℝ)/siteScale n r)

def countProj (n m r : ℕ) (i : Fin 2) :=
  frequency m r i * ((i.val:ℝ)-1/siteScale n r)

def countCov (m r : ℕ) (i j : Fin 2) :=
  frequency m r i*((if i.val=j.val then 1 else 0)-frequency m r j)

def countFirst (n m r : ℕ) (i j : Fin 2) :=
  countProj n m r i * countProj n m r j / countVar n m r

namespace Book
variable (v : Book n m r)

def projBase (i : Fin 2) :=
  if i = 0 then
    (lowWeight (m+1) r*markScale n m r*v.q-lowWeight m r*v.get .anchor)/upWeight m r
  else v.get .anchor

def countMatrix : Sheet :=
  ⟨3,![![countVar n m r,v.projBase 0,v.projBase 1],
       ![v.projBase 0,v.baseL 0 0,v.baseL 0 1],
       ![v.projBase 1,v.baseL 1 0,v.baseL 1 1]]⟩

def projCross (i j : Fin 2) := countProj n m r i * v.projBase j / countVar n m r

def covCross (i j : Fin 2) :=
  frequency m r i * (v.bin (baseKind j) i.val 0 (.raw [])-v.raw (baseKind j) [])

end Book

theorem Admissible.projBase (h : Admissible u z) (i : Fin 2) :
    u.book.projBase i = cov r (active r u.G u.H i) (number u.M) := by
  rw [Book.projBase,h.read_q]
  fin_cases i
  · exact (h.frame.upper_count u.G u.H).symm
  rfl

theorem Admissible.countMatrix (h : Admissible u z) : u.book.countMatrix.holds := by
  have hr := h.frame.hr
  have e := count_linear u.M r u.G u.H
  have t := number_gram (by omega : 1 ≤ r) h.frame.within u.M
  simp only [Book.countMatrix,h.baseL,h.projBase,countVar,← h.frame.number_rates.2,← t]
  refine Eq.mp (congrArg Positive ?_) e
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact gram_flip _ _ _

theorem Admissible.frequency_eq (h : Admissible u z) (i : Fin 2) :
    frequency m r i = mean r (mask u.M i.val) := by
  fin_cases i
  · exact h.frame.mask_rates.1.symm
  exact h.frame.mask_rates.2.symm

theorem Admissible.countProj_eq (h : Admissible u z) (i : Fin 2) :
    countProj n m r i = cov r (mask u.M i.val) (number u.M) := by
  rw [countProj,h.frequency_eq,mask_count,h.frame.number_rates.1]

theorem Admissible.countCov_eq (h : Admissible u z) (i j : Fin 2) :
    countCov m r i j = cov r (mask u.M i.val) (mask u.M j.val) := by
  rw [countCov,mask_product,h.frequency_eq,h.frequency_eq]

theorem Admissible.countFirst_eq (h : Admissible u z) (i j : Fin 2) :
    countFirst n m r i j = linearGram r (mask u.M i.val) (mask u.M j.val) := by
  rw [countFirst,h.countProj_eq j, h.frame.mask_proj,h.frame.number_rates.1,
    h.frame.number_rates.2,countVar,countProj,h.frequency_eq]

theorem Admissible.projCross (h : Admissible u z) (i j : Fin 2) :
    u.book.projCross i j = linearGram r (mask u.M i.val) (active r u.G u.H j) := by
  rw [Book.projCross,h.projBase,h.frame.mask_proj,h.frame.number_rates.1,
    h.frame.number_rates.2,countVar,countProj,h.frequency_eq]

theorem Admissible.mask_active (h : Admissible u z) (i j : Fin 2) :
    u.book.bin (baseKind j) i.val 0 (.raw []) =
      block r i.val u.M (active r u.G u.H j) u.T := by
  rw [read_bin,← zone_fixed h.frame.order.disjoint h.frame.all
    (show i.val ≤ min r u.M.card by
      have a := h.frame.hr
      have b := h.frame.hm
      rw [h.frame.size]; omega)
    (show r ≤ u.T.card by have a := h.frame.room; omega)]
  have l : (baseKind j).lower = false := by fin_cases j <;> rfl
  rw [← row_active u j]
  refine avg_congr fun X hx => ?_
  simp only [Tag.rank,Tag.choose,l,Bool.false_eq_true,↓reduceIte,pow_zero,one_mul,
    Sample.expr,avg_mul_left,← row_avg _ _ _ hx]

theorem Admissible.covCross (h : Admissible u z) (i j : Fin 2) :
    u.book.covCross i j = cov r (mask u.M i.val) (active r u.G u.H j) := by
  rw [Book.covCross,h.frequency_eq,h.mask_active,row_mean,row_active,h.frame.mask_cov (by omega)]

#print axioms Admissible.countMatrix
#print axioms Admissible.projCross
#print axioms Admissible.countFirst_eq
#print axioms Admissible.covCross
end Erdos1020.Slice.Traces.Moments
