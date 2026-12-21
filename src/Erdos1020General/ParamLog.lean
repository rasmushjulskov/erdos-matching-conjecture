import Erdos1020General.ParamTangent

/-! Bisect the interval to dispose of the quadratic local error. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

theorem bisect (f : ℝ → ℝ) (M C D : ℝ) (step : ∀ a b : ℝ, |a| ≤ M → |b| ≤ M →
    |f b - f a| ≤ C * (b-a)^2 + D * |b-a|) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |f y-f x| ≤ D * |y-x| := by
  have refine_bound (n : ℕ) (u v : ℝ) (a : |u| ≤ M) (b : |v| ≤ M) :
      |f v-f u| ≤ (1/2:ℝ)^n * C * (v-u)^2 + D*|v-u| := by
    induction n generalizing u v with
    | zero => simpa only [pow_zero,one_mul] using step u v a b
    | succ n ih =>
      have c : |(u+v)/2| ≤ M := by
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith [abs_add_le u v]
      have h := (abs_sub_le (f v) (f ((u+v)/2)) (f u)).trans
        (add_le_add (ih _ _ c b) (ih _ _ a c))
      rw [show v-(u+v)/2 = (v-u)/2 by ring,show (u+v)/2-u = (v-u)/2 by ring,
        abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
      rw [pow_succ]
      exact h.trans (le_of_eq (by ring))
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have e := ge_of_tendsto' (((p.mul_const C).mul_const ((y-x)^2)).add_const (D*|y-x|))
    (fun n => refine_bound n x y hx hy)
  simpa only [zero_mul,zero_add] using e

def remainder (n : ℕ) (x : ℝ) := Real.log (1-x) + series n x

theorem log_step {a b : ℝ} (ha : |a| ≤ 1/2) (hb : |b| ≤ 1/2) (n : ℕ) :
    |remainder n b - remainder n a| ≤
      (4+(n:ℝ)^2) * (b-a)^2 + 2*(1/2:ℝ)^n * |b-a| := by
  have p : 0 < 1-a := by linarith [le_abs_self a]
  have e := geom_sum_mul_neg a n
  have h : (∑ i ∈ range n, a^i) = (1-a^n)/(1-a) := (eq_div_iff p.ne').mpr e
  have t := (abs_add_le _ _).trans (add_le_add (log_linear ha hb)
    (series_linear (by linarith : |a| ≤ 1) (by linarith : |b| ≤ 1) n))
  have l : |a^n/(1-a)*(b-a)| ≤ 2*(1/2:ℝ)^n * |b-a| := by
    rw [abs_mul,abs_div,abs_pow,abs_of_pos p]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_iff₀ p]
    refine (pow_le_pow_left₀ (abs_nonneg a) ha n).trans ?_
    rw [mul_comm 2,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith [le_abs_self a])
  rw [← add_mul] at t
  convert (abs_sub _ _).trans (add_le_add t l) using 2
  rw [remainder,remainder,h]
  ring

theorem log_remainder (h : |x| ≤ 1/2) (n : ℕ) :
    |remainder n x| ≤ 2*(1/2:ℝ)^n * |x| := by
  have a : remainder n 0 = 0 := by simp [remainder,series]
  have t := bisect (remainder n) (1/2) (4+(n:ℝ)^2) (2*(1/2:ℝ)^n)
      (fun a b ha hb => log_step ha hb n) (show |(0:ℝ)| ≤ 1/2 by norm_num) h
  simpa only [a,sub_zero] using t

theorem series_limit (h : |x| ≤ 1/2) :
    Tendsto (fun n => series n x) atTop (𝓝 (-Real.log (1-x))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have q : Tendsto (fun n : ℕ => 2*(1/2:ℝ)^n*|x|) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (p.const_mul 2).mul_const |x|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q
    (fun n => norm_nonneg _) (fun n => ?_)
  rw [Real.norm_eq_abs,sub_neg_eq_add,add_comm]
  exact log_remainder h n

#print axioms bisect
#print axioms log_step
#print axioms log_remainder
#print axioms series_limit
end Erdos1020.Slice.Parameters
