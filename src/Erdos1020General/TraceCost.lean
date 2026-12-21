import Erdos1020General.TraceMonotone

/-! The two weights for the lift of the marked losses. In the notation
of Section 6, fee is x times ξ, keep is c, and adj is j. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n}

def dOff (m r : ℕ) := (1-1/(r:ℝ)-xParam m)*lowerFail m r
def eOff (m r : ℕ) := (1-xParam m)*lowerFail m r
def fee (m r : ℕ) := xParam m * ((1-1/(r:ℝ)*lowerFail m r)/(1-1/(r:ℝ)))
def keep (m r : ℕ) :=
  (1-lowerFail m r)*(1-xParam m/(1-1/(r:ℝ)))/(1-lowerFail (m+1) r)
def adj (m r : ℕ) := (1-eOff m r)/(1-lowerFail (m+1) r)

theorem weight_identity (hm : 2 ≤ m) (hr : 2 ≤ r) :
    upWeight m r * failure m r = lowWeight m r * (1-lowerFail m r) := by
  rw [lowerFail,sub_sub_cancel,up_eq hm hr,lowWeight]
  ring

theorem denom (hr : 3 ≤ r) : 2/3 ≤ 1-1/(r:ℝ) := by
  have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3)
    (show (3:ℝ) ≤ r by exact_mod_cast hr)
  linarith only [t]

theorem keep_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    upWeight m r*dOff m r = lowWeight m r * keep m r * (1-lowerFail (m+1) r) := by
  have a := weight_identity hm (show 2 ≤ r by omega)
  have e : 0 < 1-lowerFail (m+1) r := sub_pos.mpr (lower_lt (by omega) (by omega))
  have t : 0 < 1-1/(r:ℝ) := lt_of_lt_of_le (by norm_num) (denom hr)
  have u := congrArg (· * (1-xParam m/(1-1/(r:ℝ)))) a
  rw [fail_eq hm (by omega)] at u
  rw [dOff,keep,← mul_div_assoc,div_mul_cancel₀ _ e.ne']
  rw [← mul_assoc (lowWeight m r),← u]
  generalize 1/(r:ℝ) = y at t ⊢
  field_simp

theorem adj_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    adj m r * (1-lowerFail (m+1) r) = 1-eOff m r :=
  div_mul_cancel₀ _ (sub_pos.mpr (lower_lt (by omega) hr)).ne'

theorem adj_diff (hm : 2 ≤ m) (hr : 3 ≤ r) :
    (adj m r-keep m r)*(1-lowerFail (m+1) r) = fee m r := by
  have e : 0 < 1-lowerFail (m+1) r := sub_pos.mpr (lower_lt (by omega) (by omega))
  have t : 0 < 1-1/(r:ℝ) := lt_of_lt_of_le (by norm_num) (denom hr)
  rw [sub_mul,adj_eq hm (by omega),keep,div_mul_cancel₀ _ e.ne',eOff,fee]
  generalize 1/(r:ℝ) = y at t ⊢
  field_simp
  ring

theorem budget_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    upWeight m r*dOff m r + lowWeight m r*eOff m r =
      lowWeight m r*(1-fee m r) := by
  have a := adj_diff hm hr
  rw [sub_mul,adj_eq hm (by omega)] at a
  rw [keep_eq hm hr]
  linarith only [congrArg (lowWeight m r * ·) a]

theorem keep_range (hm : 2 ≤ m) (hr : 3 ≤ r) :
    0 ≤ keep m r ∧ keep m r ≤ 1 ∧ keep m r*lowerFail (m+1) r ≤ eOff m r := by
  have t := show 0 < 1-1/(r:ℝ) from lt_of_lt_of_le (by norm_num) (denom hr)
  have s : 2 ≤ m := by omega
  have b : 2 ≤ r := by omega
  have e := lower_drop s b
  have p := lower_pos s b
  have u := lower_lt s b
  have x := x_half s
  have z := (x_pos s).le
  have l : 0 ≤ 1-xParam m/(1-1/(r:ℝ)) :=
    sub_nonneg.mpr ((div_le_iff₀ t).mpr (by linarith only [x,denom hr]))
  have q : 1-xParam m/(1-1/(r:ℝ)) ≤ 1-xParam m :=
    sub_le_sub_left ((le_div_iff₀ t).mpr
      (mul_le_of_le_one_right z (sub_le_self _ (by positivity)))) _
  have bound : keep m r ≤ 1-xParam m := by
    rw [keep,div_le_iff₀ (by linarith only [e,u])]
    rw [mul_comm (1-xParam m)]
    exact mul_le_mul (sub_le_sub_left e 1) q l (by linarith only [e,u])
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr u.le) l) (by linarith only [e,u]),
    bound.trans (sub_le_self _ z),?_⟩
  exact mul_le_mul bound e (lower_pos (by omega) b).le (by linarith only [x])

#print axioms keep_eq
#print axioms budget_eq
#print axioms keep_range
end Erdos1020.Slice.Traces
