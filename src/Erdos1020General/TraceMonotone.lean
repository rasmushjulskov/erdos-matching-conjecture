import Erdos1020General.TraceChance

/-! Monotonicity and the rank limit for the lower avoidance probability. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {m r s i : ℕ}

theorem lower_pos (hm : 2 ≤ m) (hr : 2 ≤ r) : 0 < lowerFail m r := by
  unfold lowerFail
  linarith only [star_quarter hm hr]

theorem lower_lt (hm : 2 ≤ m) (hr : 2 ≤ r) : lowerFail m r < 1 :=
  sub_lt_self _ (target_pos hm hr)

theorem weight_lower (hm : 2 ≤ m) (hr : 2 ≤ r) : lowWeight m r ≤ lowerFail m r := by
  have pos := add_pos (target_pos hm hr) (failure_pos hm hr)
  have f := lower_pos hm hr
  have a : failure m r ≤ lowerFail m r := by
    rw [fail_eq hm hr]
    exact mul_le_of_le_one_left f.le (sub_le_self _ (by positivity))
  rw [lowWeight,div_le_iff₀ pos]
  have z := mul_le_mul_of_nonneg_right a (target_pos hm hr).le
  unfold lowerFail at *
  linarith only [z]

theorem lower_third (hm : 2 ≤ m) (hr : 2 ≤ r) : 1/3 ≤ lowerFail m r :=
  (Weights.third hm hr).trans (weight_lower hm hr)

theorem lower_drop (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowerFail (m+1) r ≤ lowerFail m r := by
  have b := Weights.ratio_low hm hr
  have z : 1 ≤ failure m r / failure (m+1) r :=
    le_of_sub_nonneg ((by positivity : 0 ≤ 1/(2*(m:ℝ)*(m+1))).trans b)
  rw [le_div_iff₀ (failure_pos (by omega) hr),one_mul,fail_eq hm hr,fail_eq (by omega) hr] at z
  exact le_of_mul_le_mul_left z
    (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using (show (1:ℝ) < r by exact_mod_cast (show 1 < r by omega)))))

def factor (m r i : ℕ) := (((m:ℝ)+1)*r-1-i)/((m:ℝ)*r-i)

theorem inv_lower (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/lowerFail (m+1) r = ∏ i ∈ range m, factor m r i := by
  have size : m+(r-1) ≤ (m+1)*r-1 := by
    have := Nat.mul_le_mul_left m hr
    rw [Nat.succ_mul]
    omega
  rw [lower_eq (by omega) hr,div_div_eq_mul_div,one_mul,Nat.add_sub_cancel,
    Weights.exchange size,Weights.desc]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have b : (m+1)*r-1-(r-1) = m*r := by rw [Nat.succ_mul]; omega
  rw [b,Nat.cast_sub (show i ≤ (m+1)*r-1 by omega),Nat.cast_sub (show i ≤ m*r by omega),
    Nat.cast_sub (show 1 ≤ (m+1)*r by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_mul,factor]

theorem factor_den (hr : 2 ≤ r) (hi : i < m) : 0 < (m:ℝ)*r-i := by
  have p := Nat.mul_le_mul_left m hr
  exact sub_pos.mpr (by exact_mod_cast (show i < m*r by omega))

theorem factor_pos (hr : 2 ≤ r) (hi : i < m) : 0 ≤ factor m r i := by
  unfold factor
  exact div_nonneg (by linarith only [factor_den hr hi,show (2:ℝ) ≤ r by exact_mod_cast hr])
    (factor_den hr hi).le

theorem lower_mono (hm : 2 ≤ m) (hr : 2 ≤ r) (h : r ≤ s) :
    lowerFail m s ≤ lowerFail m r := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have t := hr.trans h
  rw [← one_div_le_one_div (lower_pos hm hr) (lower_pos hm t),
    inv_lower (by omega) hr,inv_lower (by omega) t]
  refine prod_le_prod₀ (fun i hi => factor_pos hr (mem_range.mp hi)) ?_
  intro i hi
  have ik := mem_range.mp hi
  rw [factor,factor,div_le_div_iff₀ (factor_den hr ik) (factor_den t ik)]
  linarith only [mul_nonneg (sub_nonneg.mpr (show (r:ℝ) ≤ s by exact_mod_cast h))
    (sub_nonneg.mpr (show (i:ℝ) ≤ m by exact_mod_cast ik.le))]

theorem lower_limit (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/Weights.power m ≤ lowerFail (m+1) r := by
  have h := lower_pos (show 2 ≤ m+1 by omega) hr
  rw [← one_div_le_one_div h (one_div_pos.mpr (Weights.power_pos m)),one_div_one_div,inv_lower hm hr]
  rw [Weights.power,← card_range m,← prod_const,card_range]
  refine prod_le_prod₀ (fun i hi => factor_pos hr (mem_range.mp hi)) ?_
  intro i hi
  have t := mem_range.mp hi
  rw [factor,div_le_iff₀ (factor_den hr t)]
  field_simp
  linarith only [show (i:ℝ) ≤ m by exact_mod_cast t.le]

theorem lower_cap (hm : 15 ≤ m) (hr : 3 ≤ r) : lowerFail m r ≤ 23/50 := by
  have z : lowerFail m r ≤ lowerFail 15 r := by
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ i e ih => exact (lower_drop (by omega) (by omega)).trans ih
  refine z.trans ((lower_mono (by decide) (by decide : 2 ≤ 3) hr).trans ?_)
  rw [lower_eq (by decide) (by decide)]
  norm_num [Nat.choose]

#print axioms lower_mono
#print axioms lower_limit
#print axioms lower_cap
end Erdos1020.Slice.Traces
