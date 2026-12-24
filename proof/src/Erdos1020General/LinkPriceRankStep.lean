import Erdos1020General.WeightPower

/-! A discrete form of the limiting-weight monotonicity. The quadratic
term in the comparison between consecutive powers suffices. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
variable {m r i j : ℕ} {a : ℝ}

def lead (r : ℕ) := (1+1/((r:ℝ)-1))^r
def reciprocal (a : ℝ) (r : ℕ) := a*lead r-1/((r:ℝ)-1)

theorem second_power {t : ℝ} (h : 0 ≤ t) (u : t ≤ 1) (k : ℕ) :
    (1-t)^k ≤ 1-k*t+(k:ℝ)*(k-1)/2*t^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have w : 0 ≤ (k:ℝ)*(k-1) := by
      rcases k with _|k
      · simp
      simp only [Nat.cast_succ,add_sub_cancel_right]
      positivity
    linarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr u),
      mul_nonneg w (pow_nonneg h 3)]

theorem lead_step (hr : 3 ≤ r) :
    lead (r+1) ≤ lead r*(1-1/(2*(r:ℝ)^2)) := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have s : 1 ≤ (r:ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have f : 1+1/(r:ℝ) = (1+1/((r:ℝ)-1))*(1-1/(r:ℝ)^2) := by field_simp; ring
  have b := second_power (by positivity : 0 ≤ 1/(r:ℝ)^2)
    ((div_le_one (by positivity)).mpr (one_le_pow₀ s)) r
  have h : (1-1/(r:ℝ)^2)^r * (1+1/(r:ℝ)) ≤ 1-1/(2*(r:ℝ)^2) := by
    refine le_trans (mul_le_mul_of_nonneg_right b (by positivity)) ?_
    field_simp
    linarith only
  rw [lead,lead,Nat.cast_succ,add_sub_cancel_right,pow_succ,f,mul_pow, mul_assoc]
  rw [← f]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem lead_pos (hr : 3 ≤ r) : 0 < lead r := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  unfold lead
  positivity

theorem lead_eq (hr : 3 ≤ r) : lead r = Weights.power (r-1)*((r:ℝ)/(r-1)) := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [lead,Weights.power,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,
    ← pow_sub_one_mul (by omega : r ≠ 0)]
  congr 1
  field_simp
  ring

theorem reciprocal_step (hr : 3 ≤ r) (ha : 8/9 ≤ a) :
    reciprocal a (r+1) ≤ reciprocal a r := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have ap : 0 < a := by linarith
  have h : 9/4 ≤ Weights.power (r-1) :=
    le_trans (by norm_num [Weights.power] : (9:ℝ)/4 ≤ Weights.power 2)
      (Weights.power_mono (by decide) (by omega))
  have k : 2 ≤ a*Weights.power (r-1) := by
    linarith only [mul_le_mul ha h (by norm_num) ap.le]
  have z : 1/((r:ℝ)-1)-1/(r:ℝ) ≤ a*lead r*(1/(2*(r:ℝ)^2)) := by
    rw [lead_eq hr]
    field_simp
    linarith only [k]
  rw [reciprocal,reciprocal,Nat.cast_succ,add_sub_cancel_right]
  linarith only [z,mul_le_mul_of_nonneg_left (lead_step hr) ap.le]

theorem reciprocal_anti (hi : 3 ≤ i) (h : i ≤ r) (ha : 8/9 ≤ a) :
    reciprocal a r ≤ reciprocal a i := by
  induction r,h using Nat.le_induction with
  | base => exact le_rfl
  | succ r h ih => exact (reciprocal_step (hi.trans h) ha).trans ih

#print axioms second_power
#print axioms lead_step
#print axioms lead_eq
#print axioms reciprocal_anti
end Erdos1020.Slice.LinkPrice
