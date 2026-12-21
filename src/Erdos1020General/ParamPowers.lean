import Erdos1020General.ParamLog

/-! The power averages in the two corner expansions, computed by telescoping. -/

open Finset Filter
open scoped Topology
noncomputable section
namespace Erdos1020.Slice.Parameters
open Weights
variable {n m k i j r : ℕ} {x y : ℝ}

def location (r i : ℕ) := (i:ℝ)*reciprocal r
def powerMean (r j : ℕ) := reciprocal r * ∑ i ∈ range r, location r i ^ j

theorem location_bounds (hi : i < r) : 0 ≤ location r i ∧ location r i ≤ 1 := by
  have hr : 1 ≤ r := by omega
  have p := rec_pos hr
  rw [location]
  refine ⟨by positivity,?_⟩
  rw [reciprocal,← div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hi.le

theorem mean_zero (hr : 1 ≤ r) : powerMean r 0 = 1 := by
  rw [powerMean]
  simp only [pow_zero,sum_const,card_range,nsmul_eq_mul,mul_one,reciprocal]
  field_simp

theorem mean_bounds (hr : 1 ≤ r) (j : ℕ) : 0 ≤ powerMean r j ∧ powerMean r j ≤ 1 := by
  have hy := rec_pos hr
  constructor
  · exact mul_nonneg hy.le
      (sum_nonneg fun i hi => pow_nonneg (location_bounds (mem_range.mp hi)).1 j)
  rw [← mean_zero hr,powerMean,powerMean]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hy.le
  rw [pow_zero]
  exact pow_le_one₀ (location_bounds (mem_range.mp hi)).1 (location_bounds (mem_range.mp hi)).2

theorem adjacent (r i j : ℕ) :
    location r (i+1)^(j+1) - location r i^(j+1) =
      ∑ a ∈ range (j+1), (j+1).choose a * (reciprocal r)^(j-a) *
        (reciprocal r * location r i ^ a) := by
  rw [show location r (i+1) = location r i + reciprocal r by
    rw [location,location,Nat.cast_succ]; ring,add_pow,sum_range_succ]
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,add_sub_cancel_right]
  refine sum_congr rfl fun a ha => ?_
  rw [show j+1-a = j-a+1 by have := mem_range.mp ha; omega,pow_succ]
  ring

theorem power_sum (hr : 1 ≤ r) (j : ℕ) :
    (∑ a ∈ range (j+1), (j+1).choose a * (reciprocal r)^(j-a)*powerMean r a) = 1 := by
  simp only [powerMean,mul_sum]
  rw [sum_comm]
  have e := sum_range_sub (fun i => (location r i)^(j+1)) r
  simp only [adjacent] at e
  rw [e]
  have a : location r r = 1 := by rw [location,reciprocal]; field_simp
  have b : location r 0 = 0 := by simp [location]
  simp [a,b]

theorem power_step (hr : 1 ≤ r) (j : ℕ) :
    powerMean r j =
      (1-∑ a ∈ range j, (j+1).choose a * (reciprocal r)^(j-a)*powerMean r a) /
        ((j:ℝ)+1) := by
  have e := power_sum hr j
  rw [sum_range_succ,Nat.choose_succ_self_right,Nat.cast_succ,Nat.sub_self,pow_zero,
    mul_one] at e
  rw [eq_div_iff (by positivity)]
  linarith only [e]

def geo (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (1+geo x j)/(1-x)

theorem geo_eq (hx : x < 1) (j : ℕ) :
    (1/(1-x))^j = 1+x*geo x j := by
  have v := sub_pos.mpr hx
  induction j with
  | zero => simp [geo]
  | succ j ih =>
    rw [pow_succ,ih,geo]
    field_simp
    ring

theorem geo_bounds (hx : 0 ≤ x) (tx : x < 1) (j : ℕ) :
    0 ≤ geo x j ∧ geo x j ≤ (j:ℝ)*(1/(1-x))^j := by
  have v := sub_pos.mpr tx
  induction j with
  | zero => simp [geo]
  | succ j ih =>
    have e : 1 ≤ (1/(1-x))^j := by
      rw [geo_eq tx]
      exact le_add_of_nonneg_right (mul_nonneg hx ih.1)
    rw [geo,pow_succ,Nat.cast_succ,← mul_assoc,← div_eq_mul_one_div]
    refine ⟨div_nonneg (add_nonneg zero_le_one ih.1) v.le,
      div_le_div_of_nonneg_right ?_ v.le⟩
    linarith only [ih.2,e]

#print axioms mean_bounds
#print axioms power_step
#print axioms geo_eq
#print axioms geo_bounds
end Erdos1020.Slice.Parameters
