import Erdos1020General.OuterSpan

/-! Monotone bounds for the deletion factors, retention, price and the two avoidance weights. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

theorem fraction {a b c d : ℝ} (h : a ≤ c) (u : 0 ≤ c) (v : 0 < d) (w : d ≤ b) :
    a/b ≤ c/d := div_le_div₀ u h v w

namespace Span
variable {i : ℕ} {d : Rank ℝ} (z : Span i m r d)
include z

theorem omR : d.om/d.R ≤ omegaR m r/R r := by
  have a : xParam m*(1/(r:ℝ))/R r ≤ 1/96*(1-d.R)/d.R :=
    fraction (mul_le_mul z.xmax z.yt (by positivity) (by norm_num))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (z.e.ur.trans z.e.up))) z.e.rp z.lower
  have b : d.om/d.R ≤ 1-1/96*(1-d.R)/d.R := by
    conv_rhs => lhs; rw [← div_self z.e.rp.ne']
    rw [← sub_div]
    exact div_le_div_of_nonneg_right z.e.omR z.e.rp.le
  refine b.trans ((sub_le_sub_left a 1).trans_eq ?_)
  rw [omegaR,mul_one_div,sub_div,div_self z.R0.ne']

theorem om : d.om ≤ omegaR m r := by
  have u := (div_le_div_iff₀ z.e.rp z.R0).mp z.omR
  apply le_of_mul_le_mul_right _ z.e.rp
  exact (mul_le_mul_of_nonneg_left z.lower z.e.om.le).trans u

theorem o : 0 < omegaR m r := z.e.om.trans_le z.om

theorem lam : lambda m r ≤ 1/(1-1/96/d.R) := by
  have u := fraction z.xmax (by norm_num) z.e.rp z.lower
  exact one_div_le_one_div_of_le (sub_pos.mpr ((div_lt_one z.e.rp).mpr z.e.x)) (sub_le_sub_left u _)

theorem irat : 1/((r:ℝ)-1) = (1/(r:ℝ))/R r := by
  have := z.hr
  rw [R]
  have u := z.rp
  have e := z.R0
  unfold R at e
  field_simp

theorem urat : (1-d.U)/d.U ≤ 1/((r:ℝ)-1) := by
  rw [z.irat]
  exact fraction z.ys (by positivity) z.R0 z.upper

theorem xi_bounds : d.xi₀ ≤ xi m r ∧ xi m r ≤ d.xi := by
  rw [xi_eq z.hm' z.hr]
  constructor
  · apply z.c.x0.trans
    have le := mul_le_mul (sub_le_sub_left z.bound 1) z.urat
      (div_nonneg (sub_nonneg.mpr z.e.up) z.ru.le) (sub_nonneg.mpr z.fhi.le)
    rw [mul_one_div,← mul_div_assoc] at le
    exact add_le_add le_rfl le
  · apply le_trans _ z.c.xi
    exact add_le_add le_rfl (fraction (sub_le_sub_left z.low 1)
      (sub_nonneg.mpr (z.e.ef.trans z.e.f1.le)) z.ip z.it)

theorem inc : 1+xParam m/((r:ℝ)-1) ≤ d.I :=
  le_trans (add_le_add le_rfl (fraction z.xmax (by norm_num) z.ip z.it)) z.e.inc

theorem ret : 1/d.I ≤ retention m r := by
  have hm := z.hm
  have hp := z.rp
  have hx := z.x
  apply le_trans (one_div_le_one_div_of_le (by positivity) z.inc)
  rw [retention,xParam]
  field_simp
  exact le_rfl

theorem t0 : d.T₀ ≤ (1-lowerFail m r)/R r :=
  z.c.t0.trans (fraction (sub_le_sub_left z.bound _) (sub_nonneg.mpr z.fhi.le) z.R0 z.upper)

theorem t1 : d.T₁ ≤ feeLow m r := by
  apply z.c.t1.trans
  rw [feeLow,show d.E/d.I = 1/d.I*d.E by ring]
  exact mul_le_mul z.ret z.lt z.e.ep.le
    (le_trans (div_nonneg zero_le_one z.e.ip.le) z.ret)

theorem top_eq : feeTop m r = (1-lowerFail (m+1) r)/R r := by
  rw [feeTop,eq_div_iff z.R0.ne']
  have a := price_eq (show 2 ≤ m+1 by have := z.hm; omega) (show 2 ≤ r by have := z.hr; omega)
  rw [fail_eq (by have := z.hm; omega) (by have := z.hr; omega)] at a
  unfold R
  rw [← a]
  ring

theorem top_le : feeTop m r ≤ d.A := by
  rw [z.top_eq]
  exact le_trans (fraction (sub_le_sub_left z.lt _)
    (sub_nonneg.mpr (z.e.ef.trans z.e.f1.le)) z.e.rp z.lower) z.c.A

theorem top_pos : 0 < feeTop m r := by
  rw [z.top_eq]
  exact div_pos (sub_pos.mpr z.ehi) z.R0

theorem low_pos : 0 < feeLow m r := z.p.T₁.trans_le z.t1

theorem failure_bound : d.D ≤ failure (m+1) (r-1) := by
  have hr := z.hr
  have hm := z.hm
  rw [fail_eq (by omega) (by omega)]
  apply z.c.D.trans
  have a := z.lt.trans (lower_mono (by omega) (by omega : 2 ≤ r-1) (Nat.sub_le r 1))
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  exact mul_le_mul (sub_le_sub_left (one_div_le_one_div_of_le z.ip z.it) _) a z.e.ep.le
    (sub_nonneg.mpr ((div_le_iff₀ z.rp).mpr (by linarith only [z.r2])))

end Span

end Test

#print axioms Test.Span.omR
#print axioms Test.Span.xi_bounds
#print axioms Test.Span.ret
#print axioms Test.Span.failure_bound
end Erdos1020.Slice.Traces.Outer
