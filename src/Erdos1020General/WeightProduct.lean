import Erdos1020General.ChordEquations
import Mathlib.Data.Nat.Factorial.BigOperators

/-! The two finite product representations of the reciprocal of D.
The parameter m counts the marks, so the matching size is m+1. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {n m k r : ℕ}

theorem inv_b (hk : 2 ≤ k) (hr : 2 ≤ r) :
    1 / lowWeight k r = 1 / failure k r - 1 / ((r:ℝ)-1) := by
  have a := failure_pos hk hr
  have e := failure_ratio hk hr
  have b : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have pos : (0:ℝ) < r := by positivity
  rw [eMin] at e
  field_simp at e
  rw [lowWeight,div_div_eq_mul_div,one_mul]
  field_simp
  linarith only [e]

theorem exchange (room : m+r ≤ n) :
    (n.choose r : ℝ) / (n-m).choose r = (n.choose m : ℝ) / (n-r).choose m := by
  have a : (0:ℝ) < (n-m).choose r := by exact_mod_cast Nat.choose_pos (show r ≤ n-m by omega)
  have b : (0:ℝ) < (n-r).choose m := by exact_mod_cast Nat.choose_pos (show m ≤ n-r by omega)
  rw [div_eq_div_iff a.ne' b.ne']
  have h := Nat.choose_mul (n := n) (k := m+r) (s := m) (by omega)
  rw [Nat.add_sub_cancel_left,Nat.choose_symm_add,
    Nat.choose_mul (show r ≤ m+r by omega),Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem asc (u v j : ℕ) :
    (((u+j-1).choose j : ℕ) : ℝ) / (v+j-1).choose j =
      ∏ i ∈ range j, ((u:ℝ)+i)/(v+i) := by
  have pos : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [prod_div_distrib,← mul_div_mul_left _ _ pos.ne']
  simp only [← Nat.cast_mul,← Nat.ascFactorial_eq_factorial_mul_choose',
    Nat.ascFactorial_eq_prod_range,Nat.cast_prod,Nat.cast_add]

theorem desc (u v j : ℕ) :
    (u.choose j : ℝ) / v.choose j =
      ∏ i ∈ range j, ((u-i : ℕ):ℝ)/(v-i : ℕ) := by
  have pos : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [prod_div_distrib,← mul_div_mul_left _ _ pos.ne']
  simp only [← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range,Nat.cast_prod]

def ratio (m r i : ℕ) : ℝ := ((m:ℝ)*r+i)/((m:ℝ)*(r-1)+i)

theorem by_rank (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r = ∏ i ∈ range r, ratio m r i := by
  have e := asc (m*r) (m*(r-1)) r
  have a : (m+1)*r-1 = m*r+r-1 := by rw [Nat.succ_mul]
  have b : (m+1)*r-1-(m+1-1) = m*(r-1)+r-1 := by
    have le : m ≤ m*r := by simpa using Nat.mul_le_mul_left m (by omega : 1 ≤ r)
    rw [a,Nat.mul_sub,Nat.mul_one]
    omega
  rw [failure,div_div_eq_mul_div,one_mul,b,a,e]
  simp only [ratio,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]

def ratioM (m r i : ℕ) : ℝ := (((m:ℝ)+1)*r-(i+1))/((m:ℝ)*r-(i+1))

theorem by_marks (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r = ∏ i ∈ range m, ratioM m r i := by
  have size : m+r ≤ (m+1)*r-1 := by
    have := Nat.mul_le_mul_left m hr
    rw [Nat.succ_mul]
    omega
  rw [failure,div_div_eq_mul_div,one_mul,Nat.add_sub_cancel,exchange size,desc]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (show i ≤ (m+1)*r-1 by omega),
    Nat.cast_sub (show i ≤ (m+1)*r-1-r by omega),Nat.cast_sub (show r ≤ (m+1)*r-1 by omega),
    Nat.cast_sub (show 1 ≤ (m+1)*r by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,ratioM]
  ring

#print axioms inv_b
#print axioms by_rank
#print axioms by_marks
end Erdos1020.Slice.Weights
