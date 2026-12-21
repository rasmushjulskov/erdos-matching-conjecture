import Erdos1020General.TraceMoments

/-! A common secant for the selector at a row and at a label. The
argument uses both the mean failure t and the failure p at the last
mark. When there is one more role, b is its baseline cost. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {q k j m a d : ℕ} {b z t p v : ℝ}

def lineCost (m : ℕ) (b z t p : ℝ) :=
  ((m:ℝ)*(1-z)*t+((m:ℝ)*z-1-(m-1)*b)*p)/(m-1)

theorem line_equal (hm : 2 ≤ m) (b z t p : ℝ) :
    lineCost m b z t p = (1-b)*t -
      (1-b-m*(z-b)) * (xParam m/(1-xParam m)) * (p-t) := by
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  unfold lineCost xParam
  rw [show 1-1/(m:ℝ) = ((m:ℝ)-1)/m by field_simp]
  field_simp
  ring

theorem line_zero (hm : 2 ≤ m) (z t p : ℝ) :
    lineCost m 0 z t p = ((z-xParam m)*p+(1-z)*t)/(1-xParam m) := by
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  unfold lineCost xParam
  rw [show 1-1/(m:ℝ) = ((m:ℝ)-1)/m by field_simp]
  field_simp
  ring

theorem line_nonneg (hm : 2 ≤ m) (bz : b ≤ z) (z1 : z ≤ 1) (p0 : 0 ≤ p)
    (h : p ≤ m*t) : 0 ≤ lineCost m b z t p := by
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  refine div_nonneg ?_ g.le
  linarith only [mul_nonneg (sub_nonneg.mpr z1) (sub_nonneg.mpr h),
    mul_nonneg (mul_nonneg g.le (sub_nonneg.mpr bz)) p0]

theorem line_lower (hm : 2 ≤ m) (z1 : z ≤ 1) (h : (m:ℝ)-a ≤ m*t)
    (le : ((m:ℝ)-1)*v ≤ m-1-a+a*z) (b : ℝ) : v ≤ b+lineCost m b z t 1 := by
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  rw [← sub_le_iff_le_add',lineCost,le_div_iff₀ g]
  linarith only [le,mul_nonneg (sub_nonneg.mpr z1) (sub_nonneg.mpr h)]

theorem secant_strict (hm : 2 ≤ m) (room : m-1+j ≤ q)
    (lt : m-1 < k) (hd : d=1 ∨ d=2) (ha : a < m) :
    ((m:ℝ)-1)*response q k j a^d ≤ m-1-a+a*endpoint q j (m-1)^d := by
  have l : a ≤ m-1 := by omega
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have v := response_line l room lt
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at v
  let r := (a:ℝ)/(m-1)
  have r0 : 0 ≤ r := by unfold r; positivity
  have r1 : r ≤ 1 := (div_le_one g).mpr (by
    linarith only [show (a:ℝ)+1 ≤ m by exact_mod_cast ha])
  have e : r*((m:ℝ)-1)=a := div_mul_cancel₀ _ g.ne'
  have h : response q k j a ≤ r*endpoint q j (m-1) + (1-r) := by
    apply le_of_mul_le_mul_left _ g
    linarith only [v,e,congrArg (· * endpoint q j (m-1)) e]
  have z := secant_power hd (response_bounds _ _ _ _).1 r0 (sub_nonneg.mpr r1) (by ring) h
  linarith only [mul_le_mul_of_nonneg_left z g.le,e,congrArg (· * endpoint q j (m-1)^d) e]

theorem endpoint_le (q j m : ℕ) : endpoint q j m ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Nat.choose_le_choose j (Nat.sub_le q m)) (by positivity)

theorem endpoint_mono (h : a ≤ m) (q j : ℕ) : endpoint q j m ≤ endpoint q j a :=
  div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.choose_le_choose j (Nat.sub_le_sub_left h q)) (by positivity)

theorem endpoint_jump (hm : 2 ≤ m) (room : m+j ≤ q) :
    0 ≤ 1-endpoint q j m-m*(endpoint q j (m-1)-endpoint q j m) := by
  have e := response_line (Nat.sub_le m 1) room (Nat.lt_succ_self _)
  rw [response_eq (by omega) (by omega),Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at e
  linarith only [e]

#print axioms line_equal
#print axioms line_zero
#print axioms secant_strict
#print axioms endpoint_jump
end Erdos1020.Slice.Traces
