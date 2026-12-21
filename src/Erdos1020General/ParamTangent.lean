import Erdos1020General.ParamDirect
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Elementary local error for the polynomial approximation to minus log(1-x). -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def series (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, x^(i+1)/((i:ℝ)+1)

theorem power_linear (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) :
    |y^(n+1)-x^(n+1)-((n:ℝ)+1)*x^n*(y-x)| ≤
      ((n:ℝ)+1)*n*(y-x)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := y^(n+1)-x^(n+1)-((n:ℝ)+1)*x^n*(y-x)
    have a : |y*e| ≤ ((n:ℝ)+1)*n*(y-x)^2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans ih
    have b : |((n:ℝ)+1)*x^n*(y-x)^2| ≤ ((n:ℝ)+1)*(y-x)^2 := by
      rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),
        abs_of_nonneg (sq_nonneg (y-x))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hx)) (sq_nonneg _)
    rw [Nat.cast_succ,show y^(n+1+1)-x^(n+1+1)-((n:ℝ)+1+1)*x^(n+1)*(y-x) =
      y*e + ((n:ℝ)+1)*x^n*(y-x)^2 by unfold e; ring]
    exact (abs_add_le _ _).trans ((add_le_add a b).trans (by nlinarith [sq_nonneg (y-x)]))

theorem series_linear (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) :
    |series n y - series n x - (∑ i ∈ range n, x^i)*(y-x)| ≤ (n:ℝ)^2*(y-x)^2 := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have e := power_linear hx hy n
    have p : 0 < (n:ℝ)+1 := by positivity
    have h : |y^(n+1)/((n:ℝ)+1) - x^(n+1)/((n:ℝ)+1) - x^n*(y-x)| ≤
        (n:ℝ)*(y-x)^2 := by
      rw [show y^(n+1)/((n:ℝ)+1) - x^(n+1)/((n:ℝ)+1) - x^n*(y-x) =
          (y^(n+1) - x^(n+1) - ((n:ℝ)+1)*x^n*(y-x))/((n:ℝ)+1) by field_simp,
        abs_div,abs_of_pos p,div_le_iff₀ p]
      exact e.trans (le_of_eq (by ring))
    simp only [series,sum_range_succ,Nat.cast_succ] at ih ⊢
    have e' := (abs_add_le _ _).trans (add_le_add ih h)
    rw [← add_mul] at e'
    convert e'.trans (mul_le_mul_of_nonneg_right
      (by nlinarith : (n:ℝ)^2+n ≤ ((n:ℝ)+1)^2) (sq_nonneg _)) using 2
    ring

theorem log_linear (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    |Real.log (1-y) - Real.log (1-x) + (y-x)/(1-x)| ≤ 4*(y-x)^2 := by
  have a : 1/2 ≤ 1-x := by linarith [le_abs_self x]
  have b : 1/2 ≤ 1-y := by linarith [le_abs_self y]
  have px : 0 < 1-x := by linarith
  have py : 0 < 1-y := by linarith
  have p := div_pos py px
  rw [← Real.log_div py.ne' px.ne']
  refine abs_le.mpr ⟨?_,?_⟩
  · have c : (y-x)^2/((1-y)*(1-x)) ≤ 4*(y-x)^2 := by
      rw [div_le_iff₀ (by positivity),mul_comm 4,mul_assoc]
      exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    have d : 1-((1-y)/(1-x))⁻¹ + (y-x)/(1-x) = -((y-x)^2/((1-y)*(1-x))) := by
      field_simp
      ring
    linarith only [c,d,Real.one_sub_inv_le_log_of_pos p]
  have d : (1-y)/(1-x)-1+(y-x)/(1-x) = 0 := by field_simp; ring
  linarith only [d,Real.log_le_sub_one_of_pos p,sq_nonneg (y-x)]

#print axioms power_linear
#print axioms series_linear
#print axioms log_linear
end Erdos1020.Slice.Parameters
