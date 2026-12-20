import Erdos1020General.WeightSum

/-! Elementary bounds on (1 + 1/m)^m. Keep four terms and charge a
geometric tail for the upper estimate. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m i : ℕ}

theorem power_pos (m : ℕ) : 0 < power m := by unfold power; positivity

theorem power_succ (hm : 1 ≤ m) : power m ≤ power (m+1) := by
  let z := -1/((m:ℝ)+1)^2
  have lower : -2 ≤ z := by
    unfold z
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  have h : 1+1/((m:ℝ)+1) = (1+1/(m:ℝ)) * (1+z) := by
    unfold z
    field_simp
    ring
  have b : 1 ≤ (1+m*z) * (1+1/((m:ℝ)+1)) := by
    unfold z
    field_simp
    linarith
  have c := b.trans (mul_le_mul_of_nonneg_right (one_add_mul_le_pow lower m) (by positivity))
  rw [power,power,Nat.cast_succ,pow_succ]
  conv_rhs => lhs; rw [h,mul_pow]
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by positivity) c

theorem power_mono {l : ℕ} (hl : 1 ≤ l) (h : l ≤ m) : power l ≤ power m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (power_succ (by omega))

theorem term_ratio (hm : 1 ≤ m) (hi : i ≤ m) :
    ((i:ℝ)+1) * term m (1/m) (i+1) ≤ term m (1/m) i := by
  rw [term_step _ _ hi]
  apply mul_le_of_le_one_left (term_pos (by positivity) _ _)
  rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) i]

theorem power_budget (hm : 3 ≤ m) {j : ℕ} (hj : 4 ≤ j) (ub : j ≤ m+1) :
    4 * (∑ i ∈ range j, term m (1/m) i) + 5 * term m (1/m) j ≤ 87/8 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h := fun i (hi : i ≤ m) => term_ratio (by omega : 1 ≤ m) hi
    have e : term m (1/m) 0 = 1 := by simp [term]
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
    have a := h 0 (by omega)
    have b := h 1 (by omega)
    have c := h 2 (by omega)
    have d := h 3 hm
    norm_num at a b c d e ⊢
    linarith only [e,a,b,c,d]
  | succ j hj ih =>
    have h : (4:ℝ) ≤ j := by exact_mod_cast hj
    have e := term_ratio (by omega : 1 ≤ m) (by omega : j ≤ m)
    have t : 5 * term m (1/m) (j+1) ≤ term m (1/m) j :=
      (mul_le_mul_of_nonneg_right (by linarith : (5:ℝ) ≤ (j:ℝ)+1)
        (term_pos (by positivity) _ _)).trans e
    rw [sum_range_succ]
    linarith only [ih (by omega),t]

theorem power_upper (hm : 1 ≤ m) : power m ≤ 87/32 := by
  by_cases small : m ≤ 2
  · interval_cases m <;> norm_num [power]
  have e := power_budget (by omega : 3 ≤ m) (by omega : 4 ≤ m+1) le_rfl
  rw [power,term_sum]
  linarith only [e,term_pos (show (0:ℝ) ≤ 1/m by positivity) m (m+1)]

#print axioms power_mono
#print axioms power_upper
end Erdos1020.Slice.Weights
