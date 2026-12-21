import Erdos1020General.ParamLimit

/-! One-step errors for the two series on the entire unbounded corner. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def q : ℝ := 1/22

theorem low_x (hm : 24 ≤ m) : reciprocal m ≤ 1/24 := by
  simpa only [Nat.cast_ofNat] using rec_cap hm (by decide)

theorem wave_bound (hr : 23 ≤ r) (j : ℕ) :
    |wave r j| ≤ (23/22:ℝ)^(j+1) := by
  obtain ⟨a,b⟩ := mean_bounds (by omega : 1 ≤ r) (j+1)
  have hy := rec_pos (by omega : 1 ≤ r)
  have hy' := rec_lt (by omega : 2 ≤ r)
  obtain ⟨c,d⟩ := geo_bounds hy.le hy' (j+1)
  rw [wave,abs_div,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg a,abs_of_nonneg c,abs_of_pos (by positivity : 0 < (j:ℝ)+1),
    div_le_iff₀ (by positivity)]
  refine (mul_le_of_le_one_left c b).trans (d.trans ?_)
  rw [Nat.cast_succ,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by exact one_div_nonneg.mpr (sub_nonneg.mpr hy'.le))
      (reciprocal_cap (low_y hr)) _) (by positivity)

theorem step_L (hr : 23 ≤ r) (hx : 0 ≤ x) (tx : x ≤ 1/24) (n : ℕ) :
    |logPart x r (n+1)-logPart x r n| ≤ 2*q^(n+1) := by
  have hy := rec_pos (by omega : 1 ≤ r)
  have a : |(reciprocal r)^(n+1)/(((n+1:ℕ):ℝ)+1)| ≤ q^(n+1) := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (by simp; positivity)).trans
      (pow_le_pow_left₀ hy.le ((low_y hr).trans (by norm_num [q])) _)
  have b : |x^(n+1)*wave r n| ≤ q^(n+1) := by
    rw [abs_mul,abs_pow,abs_of_nonneg hx]
    refine (mul_le_mul (pow_le_pow_left₀ hx tx _) (wave_bound hr n)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [q]) _
  rw [show logPart x r (n+1)-logPart x r n = x^(n+1)*wave r n -
      (reciprocal r)^(n+1)/(((n+1:ℕ):ℝ)+1) by
        rw [logPart,logPart,sum_range_succ _ (n+1),sum_range_succ (fun j => x^(j+1)*wave r j) n]
        ring,
    two_mul]
  exact (abs_sub _ _).trans (add_le_add b a)

theorem step_H (hr : 23 ≤ r) (hx : 0 ≤ x) (tx : x ≤ 1/24) (n : ℕ) :
    |diffPart x r (n+1)-diffPart x r n| ≤ 24*((n:ℝ)+1)*q^(n+1) := by
  obtain ⟨a,b⟩ := geo_bounds hx (by linarith : x < 1) (n+1)
  have c : 1/(1-x) ≤ 24/23 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-x)]
    linarith
  have d : 0 < 1-x := by linarith
  have t := b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c _) (by positivity))
  rw [Nat.cast_succ] at t
  rw [diffPart,diffPart,sum_range_succ,add_sub_cancel_left,abs_mul,abs_mul,abs_pow,
    abs_of_nonneg hx,abs_of_nonneg a]
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hx tx _) (wave_bound hr n)
    (abs_nonneg _) (by positivity)) t a (by positivity)).trans (le_of_eq ?_)
  calc
    _ = 24*((n:ℝ)+1)*((1/24:ℝ)*(23/22)*(24/23))^(n+1) := by
      rw [mul_pow,mul_pow,pow_succ (1/24:ℝ)]
      ring
    _ = _ := by norm_num [q]

#print axioms wave_bound
#print axioms step_L
#print axioms step_H
end Erdos1020.Slice.Parameters
