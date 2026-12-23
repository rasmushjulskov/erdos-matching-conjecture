import Erdos1020General.PeakTrial

/-! A common denominator for the through-section quota. Cancellation leaves only the squared gap in its first term. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {a : Bid ℝ} {w : Fin n}

namespace Trial
variable (v : Trial i m r g z b a M T G H w)
include v

theorem price : gap m r * Ordered.Sections.R r ≤ lowerPrice m r := by
  have t := Low.ordered_weight v.d.q.f.hm v.d.q.f.hr
  refine mul_le_mul_of_nonneg_right ?_ v.d.p.band.R0.le
  rw [lowerDebit,le_div_iff₀ v.d.b0,mul_comm]
  exact mul_le_mul_of_nonneg_right t v.d.p.band.d0.le

theorem floor : g.d*Ordered.Sections.R r ≤ lowerPrice m r :=
  (mul_le_mul_of_nonneg_right v.d.p.band.d v.d.p.band.R0.le).trans v.price

theorem rq : 1+rate n r ≤ z.N/g.d := by
  have t : 1+rate n r = Ordered.Sections.factor m r / gap m r := by
    have d := v.d.p.band.d0
    rw [rate_eq v.d.q.f.hm v.d.q.f.hr v.d.q.f.ground,
      eq_div_iff d.ne',add_mul,div_mul_cancel₀ _ d.ne',Ordered.Sections.factor,
      Ordered.Sections.R_eq v.d.q.f.hr,gap,xParam]
    ring
  exact t.trans_le (fraction v.d.p.N (zero_le_one.trans v.d.p.N1)
    v.d.p.band.s.dp v.d.p.band.d)

theorem initial :
    (1+lo r (n-r))^2*(Ordered.Sections.R r*(1+rate n r)*energy m r G H) ≤
    ((1+1/96*g.c)^2*z.N/g.d^2)*energy m r G H*lowerPrice m r := by
  have c := pow_le_pow_left₀ (add_nonneg zero_le_one (lo_nonneg ..))
    (add_le_add_right v.d.c1 1) 2
  have y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v.rq
    v.d.p.band.R0.le) v.d.v.le
  have h := mul_nonneg (mul_nonneg v.d.p.band.R0.le
    (add_nonneg zero_le_one (rate_pos (by have := v.d.q.f.hr; omega) v.d.q.f.within).le)) v.d.v.le
  apply (mul_le_mul c y h (sq_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left v.floor
    (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans v.d.p.N1))
      (sq_nonneg _)) v.d.v.le))
  have d := v.d.p.band.s.dp
  exact le_of_eq (by field_simp)

theorem lee : 0 ≤ 1+(1/96:ℝ)^2-shift m r G H w := sub_nonneg.mpr (v.s1.trans v.d.f.sc)
theorem allow : allowance m r w G H ≤ (1+(1/96:ℝ)^2-shift m r G H w)/g.b := by
  have h := (mul_le_of_le_one_right (premium_nn v.d.q.f.hm v.d.q.f.hr) v.d.e1.le).trans v.d.p.cap
  exact fraction (sub_le_sub_right (add_le_add_right h _) _) v.lee v.d.p.band.b0 v.d.p.band.b

theorem allowance_start : allowance m r w G H ≤ (1+(1/96:ℝ)^2-a.s)/g.b :=
  v.allow.trans (div_le_div_of_nonneg_right (sub_le_sub_left v.s _) v.d.p.band.b0.le)

end Trial

end Test

#print axioms Test.Trial.initial
#print axioms Test.Trial.allowance_start
end Erdos1020.Slice.Traces.Peak
