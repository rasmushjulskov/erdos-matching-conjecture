import Erdos1020General.LinkPriceRankStep
import Erdos1020General.ParamExp

/-! No final finite rank is used as a proxy for infinity. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
variable {m r i j : ℕ} {a : ℝ}

theorem lead_exp (hr : 3 ≤ r) : Real.exp 1 ≤ lead r := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have g : 0 ≤ -1/(r:ℝ)+1 := by field_simp; linarith
  have h := pow_le_pow_left₀ g (Real.add_one_le_exp (-1/(r:ℝ))) r
  rw [← Real.exp_nat_mul,show (r:ℝ)*(-1/(r:ℝ)) = -1 by field_simp,Real.exp_neg] at h
  have t : -1/(r:ℝ)+1 = (1+1/((r:ℝ)-1))⁻¹ := by field_simp; ring
  rw [t,inv_pow] at h
  exact (inv_le_inv₀ (lead_pos hr) (Real.exp_pos 1)).mp h

theorem power_exp (hm : 1 ≤ m) : Weights.power m ≤ Real.exp 1 := by
  have h := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1/(m:ℝ))) m
  rw [← Real.exp_nat_mul,show (m:ℝ)*(1/(m:ℝ)) = 1 by field_simp] at h
  simpa only [Weights.power, add_comm] using h

theorem exp_nine : 3678794/10000000 ≤ 1/Real.exp 1 ∧ 1/Real.exp 1 ≤ 3678795/10000000 := by
  have h := Parameters.exp_rough (x := 1) (n := 12) (by norm_num)
  norm_num [Parameters.expSeries,Parameters.term,sum_range_succ,Nat.factorial] at h
  rw [le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem reciprocal_exp (hr : 3 ≤ r) (ha : 8/9 ≤ a) : a*Real.exp 1 ≤ reciprocal a r := by
  by_contra! h
  have p := sub_pos.mpr h
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(a*Real.exp 1-reciprocal a r))
  let k := r+j+1
  have hk : r ≤ k := by unfold k; omega
  have z : 1/(a*Real.exp 1-reciprocal a r) < (k:ℝ)-1 := by
    unfold k
    push_cast
    linarith only [hj,Nat.cast_nonneg (α := ℝ) r]
  have v := (one_div_lt (by positivity : 0 < a*Real.exp 1-reciprocal a r)
    (lt_trans (by positivity) z)).mp z
  have w := reciprocal_anti hr hk ha
  change a*lead k-1/((k:ℝ)-1) ≤ _ at w
  linarith only [w,v,mul_le_mul_of_nonneg_left (lead_exp (hr.trans hk)) (by linarith : 0 ≤ a)]

#print axioms lead_exp
#print axioms power_exp
#print axioms exp_nine
#print axioms reciprocal_exp
end Erdos1020.Slice.LinkPrice
