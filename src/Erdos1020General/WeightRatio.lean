import Erdos1020General.WeightApprox

/-! The quotient of adjacent failure probabilities. Working before the
normalization to b makes its linear terms telescope into the same
two-sided estimate at every rank. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}

def shift (m r i : ℕ) :=
  (i:ℝ) / (((m:ℝ)*(r-1)+i)*(((m:ℝ)-1)*r+i))

theorem shift_pos (hm : 2 ≤ m) (hr : 2 ≤ r) (i : ℕ) : 0 ≤ shift m r i := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  unfold shift
  positivity

theorem shift_ratio (hm : 2 ≤ m) (hr : 2 ≤ r) (i : ℕ) :
    ratio m r i / ratio (m-1) r i = 1+shift m r i := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [ratio,ratio,shift,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  have c : 0 < ((m:ℝ)-1)*(r-1)+i := by positivity
  have d : 0 < ((m:ℝ)-1)*r+i := by positivity
  have e : 0 < (m:ℝ)*(r-1)+i := by positivity
  field_simp
  ring

theorem shifted (hm : 2 ≤ m) (hr : 2 ≤ r) :
    failure m r / failure (m+1) r = ∏ i ∈ range r, (1+shift m r i) := by
  have a := by_rank (show 1 ≤ m-1 by omega) hr
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at a
  have b : failure m r / failure (m+1) r =
      (1 / failure (m+1) r) / (1 / failure m r) := by rw [div_div_div_comm 1,div_one,one_div_div]
  rw [b,by_rank (by omega) hr,a,← prod_div_distrib]
  exact prod_congr rfl fun i _ => shift_ratio hm hr i

theorem shift_lower (hm : 2 ≤ m) (hr : 2 ≤ r) (hi : i < r) :
    (i:ℝ) / ((m:ℝ)*(m+1)*r*(r-1)) ≤ shift m r i := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have c : (i:ℝ)+1 ≤ r := by exact_mod_cast hi
  rw [shift,show (m:ℝ)*(m+1)*r*(r-1) = ((m:ℝ)+1)*(r-1)*(m*r) by ring]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

theorem shift_upper (hm : 2 ≤ m) (hr : 2 ≤ r) (i : ℕ) :
    shift m r i ≤ (i:ℝ) / ((m:ℝ)*(m-1)*r*(r-1)) := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [shift,show (m:ℝ)*(m-1)*r*(r-1) = (m:ℝ)*(r-1)*((m-1)*r) by ring]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
      (by positivity) (by positivity))

theorem shift_sum (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1/(2*(m:ℝ)*(m+1)) ≤ ∑ i ∈ range r, shift m r i ∧
    ∑ i ∈ range r, shift m r i ≤ 1/(2*(m:ℝ)*(m-1)) := by
  have a : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  constructor
  · refine le_trans ?_ (sum_le_sum fun i hi => shift_lower hm hr (mem_range.mp hi))
    rw [← sum_div,sum_index]
    field_simp
    exact le_rfl
  refine le_trans (sum_le_sum fun i _ => shift_upper hm hr i) ?_
  rw [← sum_div,sum_index]
  field_simp
  exact le_rfl

#print axioms shifted
#print axioms shift_sum
end Erdos1020.Slice.Weights
