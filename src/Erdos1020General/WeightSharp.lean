import Erdos1020General.WeightGap

/-! Relative error in the weights and a uniform lower bound in the tails. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}

theorem delta_cap (hm : 4 ≤ m) (hr : 2 ≤ r) :
    lowWeight m r - lowWeight (m+1) r ≤ lowWeight (m+1) r * (1/(m:ℝ))^2 := by
  have pm : (4:ℝ) ≤ m := by exact_mod_cast hm
  have pr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have pos := low_pos (by omega : 2 ≤ m+1) hr
  have t : 0 < (r:ℝ)-1 := by linarith
  have d : 0 < 2*(m:ℝ)*(m-1)-1 := by nlinarith
  have c : 1+lowWeight m r/((r:ℝ)-1) ≤ 91/64 := by
    have le : lowWeight m r / ((r:ℝ)-1) ≤ 27/64 := (div_le_iff₀ t).mpr
      (by linarith only [upper hm hr,pr])
    linarith only [le]
  have z : 91/64 * (1/(2*(m:ℝ)*(m-1)-1)) ≤ (1/(m:ℝ))^2 := by
    rw [← div_eq_mul_one_div,div_pow,div_le_div_iff₀ d (by positivity)]
    nlinarith only [pm,sq_nonneg ((m:ℝ)-4)]
  rw [gap_identity (by omega) hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul c (ratio_high (by omega) hr)
      (le_trans (by positivity) (ratio_low (by omega) hr)) (by norm_num)).trans z) pos.le

theorem prod_adjust (hm : 1 ≤ m) (hr : 2 ≤ r) (j : ℕ) (hj : j ≤ m) :
    (∏ i ∈ range j, (1+adjust m r i)) ≤ (m:ℝ)*r / ((m:ℝ)*r-j) := by
  have p : 0 < (m:ℝ)*r := by positivity
  induction j with
  | zero => simp [p.ne']
  | succ j ih =>
    have a := denom hm hr (show j < m by omega)
    have b : 0 < (m:ℝ)*r-j := by linarith
    have c : 1+adjust m r j ≤ ((m:ℝ)*r-j)/((m:ℝ)*r-(j+1)) := by
      rw [adjust,← le_sub_iff_add_le',div_sub_one a.ne',
        div_le_div_iff₀ (mul_pos (by positivity) a) a]
      have h : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
      linarith only [mul_le_mul_of_nonneg_right h a.le,a]
    rw [prod_range_succ,Nat.cast_succ]
    have h : 0 ≤ adjust m r j := div_nonneg (by positivity) (mul_pos (by positivity) a).le
    exact (mul_le_mul (ih (by omega)) c (add_nonneg zero_le_one h) (by positivity)).trans_eq
      (by field_simp)

theorem inv_tail (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r ≤ power m * ((r:ℝ)/(r-1)) := by
  have a : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have b : (m:ℝ)*r/(m*r-m) = (r:ℝ)/(r-1) := by
    rw [show (m:ℝ)*r-m=m*(r-1) by ring,mul_div_mul_left _ _ (by positivity)]
  rw [by_marks hm hr]
  calc
    _ = ∏ i ∈ range m, ((1+1/(m:ℝ)) * (1+adjust m r i)) :=
      prod_congr rfl fun i hi => factor hm hr (mem_range.mp hi)
    _ = power m * ∏ i ∈ range m, (1+adjust m r i) := by rw [prod_mul_distrib,prod_const,card_range,power]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((prod_adjust hm hr m le_rfl).trans_eq b) (power_pos m).le

theorem tail (hk : 2 ≤ m) (hr : 2 ≤ r) :
    (1-1/(r:ℝ)) * (32/87) ≤ lowWeight m r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have w : 1 ≤ k := by omega
  have t : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have s : 1/lowWeight (k+1) r ≤ 87/32 * ((r:ℝ)/(r-1)) := by
    rw [inv_b hk hr]
    exact ((sub_le_self _ (by positivity)).trans (inv_tail w hr)).trans
      (mul_le_mul_of_nonneg_right (power_upper w) (by positivity))
  have p := low_pos hk hr
  field_simp at s ⊢
  linarith only [s]

#print axioms delta_cap
#print axioms tail
end Erdos1020.Slice.Weights
