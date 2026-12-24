import Erdos1020General.OuterVariance

/-! The mean shift, the lower cost and the energy retain their constants from 48 marks onward. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.From48
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

theorem second_order (hm : 48 ≤ m) (hr : 3 ≤ r) :
    lowerFail m r/lowerFail (m+1) r-1 ≤ 13/25*(xParam m)^2 := by
  apply (ratio_le (by omega : 2 ≤ m) hr).trans
  have a : (48:ℝ) ≤ m := by exact_mod_cast hm
  have e : 0 < 2*(m:ℝ)*(m-1)-1 := by nlinarith only [a,sq_nonneg ((m:ℝ)-48)]
  rw [xParam]
  field_simp
  nlinarith only [a,sq_nonneg ((m:ℝ)-48)]

theorem shift_cap (p : Frame m r M T) (o : OnLine (m+1) r G H) (hm : 48 ≤ m)
    (l : eMin (m+1) r ≤ excess r G H) (u : excess r G H ≤ eMin (m+1) r+1/10) :
    shiftAvg m r M T G H ≤ xParam m*(13/250*upWeight (m+1) r/(1-lowerFail (m+1) r)) := by
  have hr := p.hr
  have z := (up_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)).le
  have q := (cancellation p o).trans (mul_le_mul (second_order hm hr)
    (mul_le_mul_of_nonneg_left (show excess r G H-eMin (m+1) r ≤ 1/10 by
      linarith only [u]) z) (mul_nonneg z (sub_nonneg.mpr l)) (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr (lower_lt (by omega) (by omega)))]
  apply le_of_mul_le_mul_right _ (x_pos p.hm)
  linarith only [q]

variable {a : ℕ → ℝ} {u v : ℝ}

theorem cost_lower (p : Frame m r M T) (hm : 48 ≤ m)
    (b : ∀ X, 0 ≤ H X ∧ H X ≤ 1) (ha : ∀ j, 0 < a j) :
    budget (r-1) (T.card-r+1) M H T a ≤
    (1+(xParam m)^2)*spend (r-1) M T H a := by
  have hr := p.hr
  have h := budget_order p (Nat.sub_le r 1) b ha
  have t := p.old.2
  rw [p.size] at t
  rw [t,(avoids p).2] at h
  have pos := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have y : lowerFail m r/lowerFail (m+1) r ≤ 1+(xParam m)^2 := by
    linarith only [second_order hm hr,sq_nonneg (xParam m)]
  rw [div_le_iff₀ pos] at y
  apply le_of_mul_le_mul_right _ pos
  linarith only [h,mul_le_mul_of_nonneg_right y (spend_nn b ha (r-1) M T)]

theorem levy_limit (p : Frame m r M T) (o : OnLine (m+1) r G H) (hm : 48 ≤ m)
    (pos : 0 < mass m r G H T) (hu : 0 < u) (hv : 0 < v) :
    levy m r M T G H (splitRate u v) T ≤
      (1+(xParam m)^2)*(v+(u-v)*shareOne m r M T G H)*mass m r G H T := by
  have hr := p.hr
  have mt : 1 ≤ M.card := by rw [p.size]; omega
  have a := positive_rate hu hv
  have e := cost_upper p G a
  have d := cost_lower p hm o.range a
  have c := mul_nonneg (price_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)).le
    (spend_nn (ind_range G) a r M T)
  have t := le_mul_of_one_le_left c (show 1 ≤ 1+xParam m^2 by linarith only [sq_nonneg (xParam m)])
  apply (add_le_add (e.trans t) d).trans
  rw [← mul_add,split_spend (by omega) mt,split_spend (by omega) mt,p.singles.1,p.singles.2]
  have h := (single_budget p o pos).2.2.2.2
  rw [feeTop,feeLow] at h
  have g := p.spent G H
  rw [(p.pay o).1,(p.pay o).2] at g
  apply le_of_eq
  linear_combination (1+xParam m^2)*(v*g+(u-v)*h)

theorem variance_bound (p : Frame m r M T) (o : OnLine (m+1) r G H) (hm : 48 ≤ m)
    (pos : 0 < mass m r G H T) {u C C₁ s : ℝ} (hu : 0 < u) (u1 : u ≤ 1)
    (ct : totalCap m r ≤ C) (co : oneCap m r ≤ C₁) (hs : s ≤ shareOne m r M T G H) :
    energy m r M T G H ≤ energyCap (xParam m) C C₁ u s*mass m r G H T := by
  have a := positive_rate hu zero_lt_one
  have b := tariff_nn p a
  have t := penalty_cap p hu u1 ct co
  have q := (single_budget p o pos).2.2.1
  have e : (1+(u-1)*shareOne m r M T G H) ≤ 1+(u-1)*s := by
    linarith only [mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr hs)]
  have l : 0 ≤ 1+(u-1)*s := le_trans (by
    linarith only [mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr q),hu]) e
  have v := levy_limit p o hm pos hu zero_lt_one
  have w := v.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (show 0 ≤ 1+xParam m^2 by positivity)) pos.le)
  refine (aggregate p o.toPair a).trans ?_
  have z := (mul_le_mul_of_nonneg_left w b).trans (mul_le_mul_of_nonneg_right t
    (mul_nonneg (mul_nonneg (by positivity) l) pos.le))
  rw [energyCap]
  linarith only [z]

#print axioms second_order
#print axioms shift_cap
#print axioms cost_lower
#print axioms levy_limit
#print axioms variance_bound
end Erdos1020.Slice.Traces.Outer.Test.From48
