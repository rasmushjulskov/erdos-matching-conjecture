import Erdos1020General.WeightRatio

/-! A rational interval for the difference between adjacent weights. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}

theorem prod_sum_upper (n : ℕ) (g : ℕ → ℝ) (p : ∀ i, 0 ≤ g i) :
    (1-∑ i ∈ range n, g i) * (∏ i ∈ range n, (1+g i)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ ∑ i ∈ range n, g i := sum_nonneg fun i _ => p i
    have hp : 0 ≤ ∏ i ∈ range n, (1+g i) := prod_nonneg fun i _ => add_nonneg zero_le_one (p i)
    rw [prod_range_succ,sum_range_succ]
    linarith only [ih,mul_nonneg (mul_nonneg (p n) (add_nonneg hn (p n))) hp]

theorem ratio_low (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1/(2*(m:ℝ)*(m+1)) ≤ failure m r / failure (m+1) r - 1 := by
  rw [shifted hm hr,le_sub_iff_add_le,add_comm]
  exact (add_le_add_right (shift_sum hm hr).1 _).trans
    (prod_sum r (shift m r) (fun i _ => shift_pos hm hr i))

theorem ratio_high (hm : 2 ≤ m) (hr : 2 ≤ r) :
    failure m r / failure (m+1) r - 1 ≤ 1/(2*(m:ℝ)*(m-1)-1) := by
  have a : (2:ℝ) ≤ m := by exact_mod_cast hm
  have b : 0 < (m:ℝ)-1 := by linarith
  have c : 0 < 2*(m:ℝ)*(m-1)-1 := by nlinarith
  have d := prod_sum_upper r _ (shift_pos hm hr)
  rw [← shifted hm hr] at d
  have p := div_pos (failure_pos hm hr) (failure_pos (by omega : 2 ≤ m+1) hr)
  have e := (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (shift_sum hm hr).2 1) p.le).trans d
  generalize failure m r / failure (m+1) r = z at e ⊢
  rw [le_div_iff₀ c]
  field_simp at e
  linarith only [e]

theorem normalized (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowWeight m r / failure m r = 1 + lowWeight m r / ((r:ℝ)-1) := by
  have u := inv_b hm hr
  have p := low_pos hm hr
  have h := congrArg (lowWeight m r * ·) u
  rw [mul_one_div_cancel p.ne',mul_sub,← div_eq_mul_one_div,← div_eq_mul_one_div] at h
  linarith only [h]

theorem gap_identity (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowWeight m r - lowWeight (m+1) r =
      lowWeight (m+1) r * (1+lowWeight m r/((r:ℝ)-1)) *
        (failure m r / failure (m+1) r - 1) := by
  have pos := failure_pos hm hr
  have z : lowWeight (m+1) r * (1+lowWeight m r/((r:ℝ)-1)) *
      (failure m r / failure (m+1) r) = lowWeight m r * (1+lowWeight (m+1) r/((r:ℝ)-1)) := by
    rw [← normalized hm hr,← normalized (by omega) hr]
    field_simp
  rw [mul_sub,z]
  ring

theorem delta (hm : 2 ≤ m) (hr : 2 ≤ r) :
    1 / (6*(m:ℝ)*(m+1)) ≤ lowWeight m r - lowWeight (m+1) r := by
  have p := low_pos hm hr
  have t : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have a := (third (by omega : 2 ≤ m+1) hr).trans
    (le_mul_of_one_le_right (low_pos (by omega) hr).le
      (le_add_of_nonneg_right (div_nonneg p.le t.le)))
  rw [gap_identity hm hr]
  refine le_trans ?_ (mul_le_mul a (ratio_low hm hr) (by positivity) (by positivity))
  field_simp
  norm_num

#print axioms ratio_low
#print axioms ratio_high
#print axioms delta
end Erdos1020.Slice.Weights
