import Erdos1020General.ParamTail

/-! The geometric exponential tail used by the integer checker. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def expSeries (n : ℕ) (x : ℝ) := ∑ i ∈ range n, x^i/(i.factorial:ℝ)

def term (x : ℝ) (n : ℕ) := |x|^n/(n.factorial:ℝ)

theorem term_pos (x : ℝ) (n : ℕ) : 0 ≤ term x n := by unfold term; positivity

theorem exp_rough (h : |x|/(n.succ:ℝ) ≤ 1/2) :
    |Real.exp x-expSeries n x| ≤ term x n * 2 := by
  have hc : ‖(x:ℂ)‖/(n.succ:ℝ) ≤ 1/2 := by simpa using h
  unfold term expSeries
  convert Complex.exp_bound' hc using 1 <;> norm_cast

theorem exp_next (x : ℝ) (n : ℕ) :
    |Real.exp x-expSeries n x| ≤ |Real.exp x-expSeries (n+1) x| + term x n := by
  refine (abs_sub_le (Real.exp x) (expSeries (n+1) x) (expSeries n x)).trans ?_
  rw [expSeries,sum_range_succ,expSeries,add_sub_cancel_left,abs_div,abs_pow,
    abs_of_nonneg (show 0 ≤ (n.factorial:ℝ) from Nat.cast_nonneg _),term]

theorem term_step (h : |x|/(n.succ:ℝ) ≤ y) : term x (n+1) ≤ term x n*y := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (term_pos x n))
  rw [term,term,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring

theorem exp_round (hy : 0 ≤ y) (ty : y ≤ 1/2) (j : ℕ)
    (h : |x|/(n.succ:ℝ) ≤ y) :
    |Real.exp x-expSeries n x| ≤ term x n * (1/(1-y)+2*y^j) := by
  have p : 0 < 1-y := by linarith
  induction j generalizing n with
  | zero =>
    rw [pow_zero,mul_one]
    exact (exp_rough (h.trans ty)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (term_pos x n))
  | succ j ih =>
    have h' : |x|/((n+1).succ:ℝ) ≤ y := by
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (by exact_mod_cast (show n.succ ≤ (n+1).succ by omega))).trans h
    refine (exp_next x n).trans ((add_le_add_left (ih h') _).trans ?_)
    refine (add_le_add_left (mul_le_mul_of_nonneg_right (term_step h) (by positivity)) _).trans
      (le_of_eq ?_)
    rw [pow_succ]
    field_simp
    ring

theorem exp_tail (hy : 0 ≤ y) (ty : y ≤ 1/2) (h : |x|/(n.succ:ℝ) ≤ y) :
    |Real.exp x-expSeries n x| ≤ term x n / (1-y) := by
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one hy (by linarith : y < 1)
  have e := ge_of_tendsto'
    (((p.const_mul 2).const_add (1/(1-y))).const_mul (term x n))
    (fun j => exp_round hy ty j h)
  simpa only [mul_zero,add_zero,← div_eq_mul_one_div] using e

def expError : ℝ := 2^61 / (Nat.factorial 61:ℝ) / (1-2/62)

theorem exp_60 (h : |x| ≤ 2) : |Real.exp x-expSeries 61 x| ≤ expError := by
  refine (exp_tail (by norm_num : (0:ℝ) ≤ 2/62) (by norm_num)
    (?_ : |x|/((61:ℕ).succ:ℝ) ≤ 2/62)).trans ?_
  · norm_num
    linarith
  · unfold expError term
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity))
      (by norm_num)

#print axioms exp_rough
#print axioms exp_next
#print axioms term_step
#print axioms exp_round
#print axioms exp_tail
#print axioms exp_60
end Erdos1020.Slice.Parameters
