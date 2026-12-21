import Erdos1020General.TraceTable

/-! Interpretation of the table. The last column traps the entire
unbounded rank range using the limiting avoidance probability. -/

noncomputable section
namespace Erdos1020.Slice.Traces
variable {m t : ℕ}

theorem finiteF_eq (hm : 2 ≤ m) (ht : 2 ≤ t) :
    (finiteF m t:ℝ) = lowerFail m t := by
  rw [finiteF,lower_eq hm ht,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  exact mul_div_mul_left _ _ (by positivity)

theorem limitF_le (hm : 2 ≤ m) (ht : 2 ≤ t) :
    (limitF m:ℝ) ≤ lowerFail m t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [limitF,Nat.succ_sub_one]
  push_cast
  exact lower_limit (by omega) ht

theorem limitF_upper (hm : 3 ≤ m) (ht : 3 ≤ t) :
    lowWeight m t ≤ (limitF m:ℝ) := by
  rcases hm.eq_or_lt with rfl | l
  · exact (Weights.four_bounds ht).2.1.trans_eq (by norm_num [limitF])
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [limitF,Nat.succ_sub_one]
  push_cast
  exact Weights.upper_limit (by omega) (by omega)

theorem beta_eq (hm : 2 ≤ m) (ht : 2 ≤ t) :
    lowWeight m t = (1-1/(t:ℝ))*lowerFail m t/(1-1/(t:ℝ)*lowerFail m t) := by
  rw [lowWeight,fail_eq hm ht]
  congr 1
  unfold lowerFail
  ring

theorem beta_le_of_le {f u y z : ℝ} (f0 : 0 ≤ f) (le : f ≤ u) (u1 : u < 1)
    (yy : y ≤ z) (z1 : z ≤ 1) :
    (1-z)*f/(1-z*f) ≤ (1-y)*u/(1-y*u) := by
  have a : 0 < 1-z*f := sub_pos.mpr ((mul_le_of_le_one_left f0 z1).trans_lt (le.trans_lt u1))
  have b : 0 < 1-y*u := sub_pos.mpr ((mul_le_of_le_one_left (f0.trans le) (yy.trans z1)).trans_lt u1)
  rw [div_le_div_iff₀ a b]
  linarith only [mul_nonneg (sub_nonneg.mpr z1) (sub_nonneg.mpr le),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr yy) (f0.trans le)) (sub_nonneg.mpr (le.trans u1.le))]

theorem failure_le_weight (hm : 2 ≤ m) (ht : 2 ≤ t) : failure m t ≤ lowWeight m t := by
  rw [beta_eq hm ht,← fail_eq hm ht]
  have lt : 0 < 1-1/(t:ℝ)*lowerFail m t :=
    sub_pos.mpr ((mul_le_of_le_one_left (lower_pos hm ht).le
      ((one_div_le_one_div_of_le zero_lt_one (show (1:ℝ) ≤ t by exact_mod_cast (show 1 ≤ t by omega))).trans
        (by norm_num))).trans_lt (lower_lt hm ht))
  rw [le_div_iff₀ lt]
  exact mul_le_of_le_one_right (failure_pos hm ht).le
    (sub_le_self _ (mul_nonneg (by positivity) (lower_pos hm ht).le))

structure Cell.Encloses (v : Cell) (m t : ℕ) : Prop where
  bl : (v.bl:ℝ) ≤ lowWeight m t
  bh : lowWeight m t ≤ (v.bh:ℝ)
  d : failure m t ≤ (v.d:ℝ)
  f : lowerFail m t ≤ (v.f:ℝ)
  el : (v.el:ℝ) ≤ lowerFail (m+1) (t+1)
  eh : lowerFail (m+1) (t+1) ≤ (v.eh:ℝ)
  yl : (v.yl:ℝ) ≤ 1/(t:ℝ)
  yh : 1/(t:ℝ) ≤ (v.yh:ℝ)
  yn : 0 ≤ (v.yl:ℝ)

theorem actual_cell (hm : 3 ≤ m) (ht : 2 ≤ t) (u : t < 8) : (cell m t).Encloses m t := by
  have h : 2 ≤ m := by omega
  unfold cell
  simp only [ite_eq_right u.ne]
  constructor <;> push_cast
  all_goals try
    simp only [finiteF_eq h ht,finiteF_eq (by omega : 2 ≤ m+1) (by omega : 2 ≤ t+1),
      fail_eq h ht,beta_eq h ht]
  all_goals first | exact le_rfl | positivity

theorem last_cell (hm : 3 ≤ m) (ht : 8 ≤ t) : (cell m 8).Encloses m t := by
  have h : 2 ≤ m := by omega
  have s : 2 ≤ t := by omega
  have k : 2 ≤ m+1 := by omega
  have f := limitF_le h s
  have b := limitF_upper hm (by omega : 3 ≤ t)
  have y : 1/(t:ℝ) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ht)
  unfold cell
  simp only [ite_true]
  refine ⟨?_,b,(failure_le_weight h s).trans b,?_,limitF_le k (by omega),?_,?_,?_,?_⟩
  · split
    · subst m
      push_cast
      exact (Weights.four_bounds (by omega)).1
    push_cast
    rw [beta_eq h s]
    exact beta_le_of_le (by unfold limitF; positivity) f (lower_lt h s) y (by norm_num)
  · rw [finiteF_eq h (by decide : 2 ≤ 8)]
    exact lower_mono h (by decide) ht
  · rw [finiteF_eq k (by decide : 2 ≤ 8+1)]
    exact lower_mono k (by decide) (by omega)
  · push_cast; positivity
  · push_cast; exact y
  · norm_num

theorem table_encloses (hm : 3 ≤ m) (ht : 2 ≤ t) : (cell m (min t 8)).Encloses m t := by
  rcases lt_or_ge t 8 with b | b
  · rw [min_eq_left b.le]; exact actual_cell hm ht b
  rw [min_eq_right b]; exact last_cell hm b

#print axioms table_encloses
end Erdos1020.Slice.Traces
