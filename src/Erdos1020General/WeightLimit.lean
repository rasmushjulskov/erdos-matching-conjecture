import Erdos1020General.WeightPower

/-! The limiting weight is an upper bound at every rank. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}

theorem inv_two (hm : 1 ≤ m) :
    1 / lowWeight (m+1) 2 = 3 - 2/((m:ℝ)+1) := by
  rw [inv_b (by omega) (by decide),by_rank hm (by decide)]
  norm_num [ratio,prod_range_succ]
  field_simp
  ring

theorem two (hm : 3 ≤ m) : power m ≤ 1 / lowWeight (m+1) 2 := by
  rw [inv_two (by omega)]
  by_cases small : m ≤ 6
  · interval_cases m <;> norm_num [power]
  have a : (8:ℝ) ≤ m+1 := by exact_mod_cast (show 8 ≤ m+1 by omega)
  have b : 2 / ((m:ℝ)+1) ≤ 1/4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith only [b,power_upper (by omega : 1 ≤ m)]

theorem enough (hm : 1 ≤ m) (hr : 2 ≤ r)
    (test : (2*(r:ℝ)-1) ≤ power m * ((r:ℝ)-1)) :
    power m ≤ 1/lowWeight (m+1) r := by
  have b : (2:ℝ) ≤ r := by exact_mod_cast hr
  have p : 0 < 2*(r:ℝ)-1 := by linarith
  have t : 0 < (r:ℝ)-1 := by linarith
  have le : 1/((r:ℝ)-1) ≤ power m * (1/(2*(r:ℝ)-1)) := by
    rw [← div_eq_mul_one_div,div_le_div_iff₀ t p,one_mul]
    exact test
  rw [inv_b (by omega) hr]
  linarith only [le,lower_inv hm hr]

theorem three (hm : 3 ≤ m) : power m ≤ 1/lowWeight (m+1) 3 := by
  by_cases small : m ≤ 5
  · rw [inv_b (by omega) (by decide),by_rank (by omega) (by decide)]
    interval_cases m <;> norm_num [power,prod_range_succ,ratio]
  have a := power_mono (by decide) (by omega : 6 ≤ m)
  have h : (5:ℝ)/2 ≤ power 6 := by norm_num [power]
  apply enough (by omega) (by decide)
  push_cast
  linarith only [a,h]

theorem three_marks (hm : 3 ≤ m) : (64:ℝ)/27 ≤ power m := by
  refine le_trans ?_ (power_mono (by decide) hm)
  norm_num [power]

theorem inv_limit (hm : 3 ≤ m) (hr : 2 ≤ r) : power m ≤ 1 / lowWeight (m+1) r := by
  obtain rfl | hr := hr.eq_or_lt
  · exact two hm
  rcases (show 3 ≤ r by omega).eq_or_lt with rfl | h
  · exact three hm
  have a : (4:ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
  apply enough (by omega) (by omega)
  linarith only [a,mul_le_mul_of_nonneg_right (three_marks hm)
    (by linarith : 0 ≤ (r:ℝ)-1)]

theorem upper_limit (hm : 3 ≤ m) (hr : 2 ≤ r) : lowWeight (m+1) r ≤ 1/power m := by
  rw [le_div_iff₀ (power_pos _),mul_comm]
  exact (le_div_iff₀ (low_pos (by omega) hr)).mp (inv_limit hm hr)

theorem upper (hk : 4 ≤ m) (hr : 2 ≤ r) : lowWeight m r ≤ 27/64 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  refine (upper_limit (by omega) hr).trans ?_
  rw [div_le_iff₀ (power_pos _)]
  linarith only [three_marks (by omega : 3 ≤ m)]

#print axioms upper_limit
#print axioms upper
end Erdos1020.Slice.Weights
