import Erdos1020General.WeightGap

/-! Products in either reciprocal variable and the change of normalization. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def reciprocal (a : ℕ) := 1 / (a:ℝ)
def den (y d : ℝ) := 1-d*y/(1-y)
def weight (y d : ℝ) := d / den y d
def gap (m r : ℕ) :=
  (lowWeight m r-lowWeight (m+1) r) / rate ((m+1)*r-1) r

theorem rec_pos (hm : 1 ≤ m) : 0 < reciprocal m := by unfold reciprocal; positivity

theorem rec_lt (hr : 2 ≤ r) : reciprocal r < 1 := by
  rw [reciprocal,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast (show 1 < r by omega)

theorem rec_prev (hr : 2 ≤ r) :
    reciprocal (r-1) = reciprocal r/(1-reciprocal r) := by
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have b := sub_pos.mpr (rec_lt hr)
  unfold reciprocal at *
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  field_simp

theorem den_eq (hk : 2 ≤ k) (hr : 2 ≤ r) :
    den (reciprocal r) (failure k r) = failure k r / lowWeight k r := by
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have b := sub_pos.mpr (rec_lt hr)
  have f := failure_pos hk hr
  have l := low_pos hk hr
  have e := inv_b hk hr
  unfold den reciprocal at *
  field_simp at e ⊢
  linarith only [e]

theorem den_pos (hk : 2 ≤ k) (hr : 2 ≤ r) : 0 < den (reciprocal r) (failure k r) :=
  (den_eq hk hr).symm ▸ div_pos (failure_pos hk hr) (low_pos hk hr)

theorem weight_eq (hk : 2 ≤ k) (hr : 2 ≤ r) :
    weight (reciprocal r) (failure k r) = lowWeight k r := by
  rw [weight,den_eq hk hr,div_div_eq_mul_div]
  exact mul_div_cancel_left₀ _ (failure_pos hk hr).ne'

theorem inv_rate (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1 / rate ((m+1)*r-1) r = (m:ℝ) - reciprocal r := by
  have a : 1 ≤ m*r := Nat.mul_pos (by omega) (by omega)
  rw [rate,div_div_eq_mul_div,one_mul,Nat.succ_mul,
    show m*r+r-1-r = m*r-1 by omega,Nat.cast_sub a,Nat.cast_one,Nat.cast_mul,reciprocal]
  field_simp

theorem weighted_gap (hm : 2 ≤ m) (hr : 2 ≤ r) :
    gap m r = ((m:ℝ)-reciprocal r) * (failure m r - failure (m+1) r) /
      (den (reciprocal r) (failure (m+1) r)*den (reciprocal r) (failure m r)) := by
  have a := den_pos hm hr
  have b := den_pos (by omega : 2 ≤ m+1) hr
  rw [gap,div_eq_mul_one_div,inv_rate hm hr,← weight_eq hm hr,
    ← weight_eq (by omega : 2 ≤ m+1) hr,weight,weight]
  field_simp
  unfold den
  ring

def varyingRank (k : ℕ) (y : ℝ) :=
  ∏ i ∈ range (k-1), (1-1/((k:ℝ)-(i+1)*y))

def varyingRows (x : ℝ) (r : ℕ) :=
  ∏ i ∈ range r, (1-1/((r:ℝ)+i*x))

theorem fixed_marks (hm : 1 ≤ m) (hr : 2 ≤ r) :
    varyingRank (m+1) (reciprocal r) = failure (m+1) r := by
  rw [← inv_inv (failure _ _),← one_div (failure (m+1) r),by_marks hm hr,← prod_inv_distrib,
    varyingRank,Nat.add_sub_cancel]
  refine prod_congr rfl fun i hi => ?_
  have h := Weights.denom hm hr (mem_range.mp hi)
  have h' : 0 < ((m:ℝ)+1)*r-(i+1) := by linarith
  rw [Nat.cast_add,Nat.cast_one,reciprocal,ratioM,inv_div]
  rw [show (m:ℝ)+1-(i+1)*(1/(r:ℝ)) = ((m+1)*r-(i+1))/(r:ℝ) by field_simp]
  field_simp
  ring

theorem fixed_rank (hm : 1 ≤ m) (hr : 2 ≤ r) :
    varyingRows (reciprocal m) r = failure (m+1) r := by
  rw [← inv_inv (failure _ _),← one_div (failure (m+1) r),by_rank hm hr,← prod_inv_distrib,varyingRows]
  refine prod_congr rfl fun i _ => ?_
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [reciprocal,ratio,inv_div]
  rw [show (r:ℝ)+i*(1/(m:ℝ)) = (m*r+i)/(m:ℝ) by field_simp]
  field_simp
  ring

#print axioms rec_prev
#print axioms weight_eq
#print axioms inv_rate
#print axioms weighted_gap
#print axioms fixed_marks
#print axioms fixed_rank
end Erdos1020.Slice.Parameters
