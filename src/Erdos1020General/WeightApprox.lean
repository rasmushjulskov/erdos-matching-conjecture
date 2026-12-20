import Erdos1020General.WeightLimit

/-! Seven binomial terms prove the affine upper bound for b. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}

def early (x : ℝ) :=
  1957/720 - 65*x/48 + 173*x^2/144 - 47*x^3/48 + 209*x^4/360 - x^5/6

def linear (x : ℝ) := 46/125*(1+x/2)

theorem term_next (hm : 1 ≤ m) (hi : i ≤ m) :
    term m (1/m) (i+1) = ((1 - (i:ℝ)*(1/m)) / (i+1)) * term m (1/m) i := by
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
  rw [term_step _ _ hi]
  field_simp

theorem seven (hm : 6 ≤ m) : early (1/m) ≤ power m := by
  have p {i : ℕ} (h : i ≤ m) := term_next (show 1 ≤ m by omega) h
  have f : (∑ i ∈ range 7, term m (1/m) i) = early (1/m) := by
    simp only [sum_range_succ,sum_range_zero]
    rw [p (by omega : 5 ≤ m),p (by omega : 4 ≤ m),p (by omega : 3 ≤ m),
      p (by omega : 2 ≤ m),p (by omega : 1 ≤ m),p (by omega : 0 ≤ m)]
    rw [show term m (1/m) 0 = 1 by simp [term]]
    unfold early
    push_cast
    ring
  rw [← f,power,term_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
    term_pos (by positivity) _ _

theorem linear_sign (hm : 6 ≤ m) : 1 ≤ early (1/m) * linear (1/m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.cast_add,early,linear]
  push_cast
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem power_linear (hm : 3 ≤ m) : 1 ≤ power m * linear (1/m) := by
  by_cases small : m ≤ 5
  · interval_cases m <;> norm_num [power,linear]
  have h : 6 ≤ m := by omega
  exact (linear_sign h).trans (mul_le_mul_of_nonneg_right (seven h) (by unfold linear; positivity))

theorem affine (hm : 3 ≤ m) (hr : 2 ≤ r) : lowWeight (m+1) r ≤ linear (1/m) := by
  refine (upper_limit hm hr).trans ?_
  rw [div_le_iff₀ (power_pos m),mul_comm]
  exact power_linear hm

#print axioms seven
#print axioms affine
end Erdos1020.Slice.Weights
