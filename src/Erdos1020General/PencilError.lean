import Erdos1020General.PencilStrip
import Erdos1020General.PencilGrid

/-! Four truncation errors for a short computation on the two-dimensional corner. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters Weights
noncomputable section
variable {m r : ℕ} {x : ℝ}

def smallError : ℝ := 1/2^31

theorem short_tails : tailL 8 ≤ smallError ∧ tailH 8 ≤ smallError ∧ tailG 5 ≤ smallError := by
  norm_num [tailL,tailH,q,tailG,smallError]

theorem short_exp (hx : |x| ≤ 2) : |Real.exp x - nest x 0 18| ≤ smallError := by
  rw [nest_exp]
  refine (exp_rough (n := 19) (by norm_num; linarith)).trans ?_
  unfold Parameters.term
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  norm_num [smallError,Nat.factorial]

theorem small_log (hm : 24 ≤ m) (hr : 24 ≤ r) : |logValue m r| ≤ 2 := by
  have h := restore_log hm (show 23 ≤ r by omega)
  have f := failure_pos (show 2 ≤ m+1 by omega) (show 2 ≤ r by omega)
  have a : 1 ≤ (r:ℝ)-1 := by
    have hr' : 24 ≤ (r:ℝ) := by exact_mod_cast hr
    linarith
  have b := inv_D_upper (show 1 ≤ m by omega) (show 2 ≤ r by omega)
  have c := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) a
  have u : 1/failure (m+1) r ≤ 4 := by linarith
  rw [div_le_iff₀ f] at u
  have d : 4 ≤ Real.exp 2 := by
    have p : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith
  have e := failure_le_weight (show 2 ≤ m+1 by omega) (show 2 ≤ r by omega)
  have v := up_nonneg (show 2 ≤ m+1 by omega) (show 2 ≤ r by omega)
  unfold upWeight at v
  rw [abs_le,← Real.exp_le_exp,← Real.exp_le_exp (x := logValue m r),h,Real.exp_neg]
  constructor
  · rw [← one_div,div_le_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left d f.le]
  linarith

end

#print axioms short_tails
#print axioms short_exp
#print axioms small_log
end Erdos1020.Slice.Traces.Pencil.Calc
