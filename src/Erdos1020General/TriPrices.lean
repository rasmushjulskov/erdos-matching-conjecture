import Erdos1020General.TraceWindow

/-! Exterior prices when there are two marks. The two coefficients
have a common factor, so they can be estimated before rounding. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n t : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def factor2 (t : ℕ) := max 1 (2*(1-lowerFail 3 (t+1)))
def price2 (t : ℕ) := (2+1/(t:ℝ))/(4*lowerFail 3 (t+1))
def price1 (t : ℕ) := 2*lowerFail 2 t*price2 t

theorem fail_two (ht : 2 ≤ t) : lowerFail 2 t = (t:ℝ)/(2*t-1) := by
  apply inv_injective
  rw [← one_div,inv_lower (by decide : 1 ≤ 1) ht]
  norm_num [factor]

theorem fail_three (ht : 2 ≤ t) :
    lowerFail 3 (t+1) = ((2*(t:ℝ)+1)*(2*t+2))/((3*t+1)*(3*t+2)) := by
  apply inv_injective
  rw [← one_div,inv_lower (by decide : 1 ≤ 2) (by omega : 2 ≤ t+1)]
  norm_num [factor,prod_range_succ]
  ring_nf

theorem price2_pos (ht : 2 ≤ t) : 0 < price2 t := by
  have := lower_pos (by decide : 2 ≤ 3) (by omega : 2 ≤ t+1)
  unfold price2
  positivity

theorem fee_endpoint (ht : 2 ≤ t) :
    1/2 ≤ lowerFail 2 t ∧ lowerFail 2 t ^ 2 ≤ 1/2 ∧ lowerFail 3 (t+1) ≤ 15/28 := by
  have q : lowerFail 2 2 ≤ 2/3 := by rw [fail_two le_rfl]; norm_num
  have g : lowerFail 3 (2+1) ≤ 15/28 := by rw [fail_three le_rfl]; norm_num
  exact ⟨(Weights.two_eq ht).symm.le.trans (weight_lower le_rfl ht),
    (pow_le_pow_left₀ (lower_pos le_rfl ht).le
      ((lower_mono le_rfl le_rfl ht).trans q) 2).trans (by norm_num),
    (lower_mono (by decide) (by decide : 2 ≤ 2+1) (by omega)).trans g⟩

theorem price_top (ht : 2 ≤ t) :
    1/2 ≤ price2 t*((1-lowerFail 3 (t+1))*(1+1/(t:ℝ))) := by
  have e : price2 t*((1-lowerFail 3 (t+1))*(1+1/(t:ℝ))) =
      (5*(t:ℝ)+3)/(8*t) := by
    rw [price2,fail_three ht]
    field_simp
    ring
  rw [e]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) t]

theorem price_bottom (ht : 2 ≤ t) :
    1/2*(2+1/(t:ℝ)) = price2 t*(2*lowerFail 3 (t+1)) := by
  have := lower_pos (by decide : 2 ≤ 3) (by omega : 2 ≤ t+1)
  unfold price2
  field_simp
  norm_num

theorem tiers (ht : 2 ≤ t) : Tier 2 t 1 (price1 t) ∧ Tier 2 t 2 (price2 t) := by
  have b := Weights.two_eq ht
  have g : failure 2 t ≤ 1/2 := (failure_le_weight le_rfl ht).trans_eq b
  have q := (pow_le_pow_left₀ (failure_pos le_rfl ht).le g 2).trans (by norm_num : (1/2:ℝ)^2 ≤ 1/2)
  obtain ⟨z,s,_⟩ := fee_endpoint ht
  have h : price2 t ≤ price1 t := le_mul_of_one_le_left (price2_pos ht).le (by linarith only [z])
  have e : 0 ≤ (1-lowerFail 3 (t+1))*(1+1/(t:ℝ)) :=
    mul_nonneg (sub_nonneg.mpr (lower_lt (by decide) (by omega)).le) (by positivity)
  simp only [Tier,upWeight,b,Nat.cast_ofNat,pow_one,max_eq_right g,max_eq_right q,
    max_eq_right s,max_eq_left z]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · linarith only [price_top ht,mul_le_mul_of_nonneg_right h e]
  · unfold price1
    linarith only [congrArg (2*lowerFail 2 t * ·) (price_bottom ht)]
  · linarith only [price_top ht]
  linarith only [price_bottom ht]

theorem prices_large (ht : 3 ≤ t) :
    price1 t * factor2 t ≤ 11/8 ∧ price2 t * factor2 t ≤ 5/4 := by
  have s : 2 ≤ t := by omega
  have p := price2_pos s
  have b : 0 ≤ price1 t :=
    mul_nonneg (mul_nonneg (by norm_num) (lower_pos le_rfl s).le) p.le
  rw [factor2,mul_max_of_nonneg _ _ b,mul_max_of_nonneg _ _ p.le]
  simp only [max_le_iff,price1,price2,fail_two s,fail_three s]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  push_cast
  rw [show 2*((3:ℝ)+j)-1=5+2*j by ring]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> field_simp <;>
    apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem prices_small : price1 2 * factor2 2 ≤ 14/9 ∧ price2 2 * factor2 2 ≤ 7/6 := by
  norm_num [price1,price2,factor2,fail_two le_rfl,fail_three le_rfl,max_def]

#print axioms tiers
#print axioms prices_large
#print axioms prices_small
end Erdos1020.Slice.Traces
