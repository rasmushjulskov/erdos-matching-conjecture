import Erdos1020General.ParamExpand

/-! Convergence to the logarithm and to the scaled difference of adjacent logarithms. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

theorem rec_cap (hk : k ≤ r) (h : 1 ≤ k) : reciprocal r ≤ 1/(k:ℝ) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk)

theorem low_y (hr : 23 ≤ r) : reciprocal r ≤ 1/23 := by
  simpa only [Nat.cast_ofNat] using rec_cap hr (by decide)

theorem reciprocal_cap (hx : x ≤ 1/23) : 1/(1-x) ≤ 23/22 := by
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  linarith

theorem index_bounds (hr : 23 ≤ r) (hx : 0 ≤ x) (tx : x ≤ 1/23) (hi : i < r) :
    |atIndex x r i| ≤ 1/2 ∧ |divided x r i| ≤ 1/2 := by
  obtain ⟨hl,hu⟩ := location_bounds hi
  have a : |atIndex x r i| ≤ 1/23 := by
    rw [atIndex,abs_neg,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right hx hu).trans tx
  have p := sub_pos.mpr (rec_lt (by omega : 2 ≤ r))
  refine ⟨by linarith,?_⟩
  rw [divided,abs_mul,abs_of_pos (by positivity : 0 < 1/(1-reciprocal r))]
  exact (mul_le_mul a (reciprocal_cap (low_y hr)) (by positivity) (by norm_num)).trans
    (by norm_num)

theorem log_prod (hr : 2 ≤ r) (hx : 0 ≤ x) :
    Real.log (varyingRows x r) = -(r:ℝ)* -Real.log (1-reciprocal r) +
      ∑ i ∈ range r, (-Real.log (1-atIndex x r i) - -Real.log (1-divided x r i)) := by
  have a : 1 < (r:ℝ) := by exact_mod_cast (show 1 < r by omega)
  have f (i : ℕ) (_ : i ∈ range r) : 1-1/((r:ℝ)+i*x) ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos,div_lt_iff₀ (by positivity),one_mul]
    exact lt_of_lt_of_le a (le_add_of_nonneg_right (by positivity))
  have e := sum_const (s := range r) (Real.log (1-reciprocal r))
  rw [card_range,nsmul_eq_mul] at e
  rw [varyingRows,Real.log_prod f,neg_mul_neg,← e,← sum_add_distrib]
  exact sum_congr rfl fun i hi => log_factor hr hx (mem_range.mp hi)

theorem log_limit (hr : 23 ≤ r) (hx : 0 ≤ x) (tx : x ≤ 1/23) :
    Tendsto (logPart x r) atTop (𝓝 (Real.log (varyingRows x r))) := by
  have a : |reciprocal r| ≤ 1/2 := by
    rw [abs_of_pos (rec_pos (by omega))]
    linarith [low_y hr]
  have p := (series_limit a).comp (tendsto_add_atTop_nat 1)
  have t := (show 2 ≤ r by omega)
  rw [log_prod t hx,show logPart x r = _ from funext (log_terms t x)]
  refine (p.const_mul (-(r:ℝ))).add (tendsto_finsetSum (range r) fun i hi => ?_)
  have g := index_bounds hr hx tx (mem_range.mp hi)
  exact (series_limit g.1).sub (series_limit g.2)

def logValue (m r : ℕ) := Real.log (failure (m+1) r)
def deltaLog (m r : ℕ) :=
  (Real.log (failure m r)-logValue m r)/(reciprocal m)^2

theorem limit_L (hm : 23 ≤ m) (hr : 23 ≤ r) :
    Tendsto (logPart (reciprocal m) r) atTop (𝓝 (logValue m r)) := by
  rw [logValue,← fixed_rank (by omega) (by omega)]
  exact log_limit hr (rec_pos (by omega)).le (low_y hm)

theorem limit_H (hm : 24 ≤ m) (hr : 23 ≤ r) :
    Tendsto (diffPart (reciprocal m) r) atTop (𝓝 (deltaLog m r)) := by
  have a := limit_L (by omega : 23 ≤ m-1) hr
  rw [logValue,Nat.sub_add_cancel (by omega : 1 ≤ m),rec_prev (by omega : 2 ≤ m)] at a
  have b := (a.sub (limit_L (by omega : 23 ≤ m) hr)).div_const ((reciprocal m)^2)
  have p := rec_pos (by omega : 1 ≤ m)
  simp only [diff_terms (rec_lt (by omega : 2 ≤ m)),mul_div_cancel_left₀ _
    (show (reciprocal m)^2 ≠ 0 by positivity)] at b
  exact b

#print axioms index_bounds
#print axioms log_prod
#print axioms log_limit
#print axioms limit_L
#print axioms limit_H
end Erdos1020.Slice.Parameters
