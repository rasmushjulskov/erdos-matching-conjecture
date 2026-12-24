import Erdos1020General.OuterPlaceMax
import Erdos1020General.OuterBaseRates

/-! A report in the chosen box. Bound both shadow averages before taking the singleton probabilities. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

structure Boxed (i m r : ℕ) (d : Rank ℝ) (b : Slab ℝ) (w : Rates ℝ) (v : Report) : Prop where
  z : Span i m r d
  t : Signs b w
  j : Initial d b w
  h : Budget m r v
  f : Fits b v

namespace Boxed
variable {i : ℕ} {d : Rank ℝ} {b : Slab ℝ} {w : Rates ℝ} {v : Report} (p : Boxed i m r d b w v)
include p

theorem W : 0 < v.w := p.t.L.trans_le p.f.1
theorem U : 0 < v.u := p.W.trans_le p.h.mean.1
theorem wW : v.w ≤ b.W := p.f.2.1
theorem lt : v.w < 1 := p.wW.trans_lt p.t.W
theorem pp : 0 ≤ v.p' := p.h.fees.1.trans p.h.fees.2.1
theorem sp : 0 ≤ v.s := p.h.fees.2.2.1
theorem nw : 0 < R r*v.w := mul_pos p.z.R0 p.W
theorem yw : (1-d.U)*(1-b.W) ≤ (1/(r:ℝ))*(1-v.w) :=
  mul_le_mul p.z.ys (sub_le_sub_left p.wW _) (sub_nonneg.mpr p.t.W.le) (by positivity)

theorem yl : 0 ≤ (1-d.U)*(1-b.W) :=
  mul_nonneg (sub_nonneg.mpr p.z.e.up) (sub_nonneg.mpr p.t.W.le)

theorem yu : (1/(r:ℝ))*(1-v.w) ≤ 1 :=
  mul_le_one₀ (by have := p.z.R0; unfold R at this; linarith only [this])
    (sub_nonneg.mpr p.lt.le) (sub_le_self _ p.W.le)

theorem den : 0 < 1-1/(r:ℝ)*lowerFail (m+1) r*(1-v.w) := by
  rw [mul_right_comm]
  exact sub_pos.mpr ((mul_le_of_le_one_left p.z.elo.le p.yu).trans_lt p.z.ehi)

theorem lower : w.c*v.w ≤ v.u := by
  have u := mul_le_mul p.yw p.z.lt p.z.e.ep.le (p.yl.trans p.yw)
  rw [mul_right_comm,mul_right_comm (1/(r:ℝ))] at u
  have l := one_div_le_one_div_of_le p.den (sub_le_sub_left u 1)
  have f := mul_le_mul_of_nonneg_right (p.j.c.trans l) p.W.le
  rw [one_div,inv_mul_eq_div] at f
  exact f.trans p.h.top

theorem upper :
    v.low ≤ b.W*(1-(1-d.U)*(1-b.W))/(1-(1-d.U)*d.F*(1-b.W)) := by
  have su := p.yu
  have sl := p.yl
  have bw := p.yw
  have e := p.z.high
  have f := sub_pos.mpr p.z.e.f1
  have k : 0 < 1-(1-d.U)*d.F*(1-b.W) := by
    rw [mul_right_comm]
    exact sub_pos.mpr ((mul_le_of_le_one_left p.z.f.le (bw.trans su)).trans_lt p.z.e.f1)
  have a : (1-1/(r:ℝ)*(1-v.w))*(1-(1-d.U)*d.F*(1-b.W)) ≤
      (1-(1-d.U)*(1-b.W))*(1-1/(r:ℝ)*lowerFail (m+1) r*(1-v.w)) := by
    have q := mul_nonneg (sub_nonneg.mpr bw) f.le
    have x := mul_nonneg (sub_nonneg.mpr (bw.trans su))
      (mul_nonneg (sl.trans bw) (sub_nonneg.mpr e))
    linarith only [q,x]
  apply p.h.bottom.trans
  rw [div_le_div_iff₀ p.den k,mul_assoc,mul_assoc b.W]
  exact mul_le_mul p.wW a (mul_nonneg (sub_nonneg.mpr su) k.le) p.t.W0.le

end Boxed

end Test

#print axioms Test.Boxed.lower
#print axioms Test.Boxed.upper
end Erdos1020.Slice.Traces.Outer
