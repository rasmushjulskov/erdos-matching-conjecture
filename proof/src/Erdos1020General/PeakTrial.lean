import Erdos1020General.PeakTangent

/-! Suppose the shift and variance both reach their respective thresholds. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

structure Trial (i m r : ℕ) (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ) (a : Bid ℝ)
    (M T : Row n) (G : Family n) (H : Row n → ℝ) (w : Fin n) : Prop where
  d : Block i m r g z b M T G H
  p : Price g z b a
  u : Rebate g z b a
  s : a.s ≤ shift m r G H w
  h : a.L*(1-excess r G H) ≤ energy m r G H

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {a : Bid ℝ} {w : Fin n}

namespace Trial
variable (v : Trial i m r g z b a M T G H w)
include v


theorem S0 : 0 < a.s := (mul_pos (by norm_num) v.d.p.Zp).trans v.p.s0
theorem s0 : 0 < shift m r G H w := v.S0.trans_le v.s
theorem s1 : shift m r G H w ≤ b.S := v.d.top w
theorem e0 : 0 ≤ b.S-shift m r G H w := sub_nonneg.mpr v.s1
theorem e1 : b.S-shift m r G H w ≤ b.S-a.s := sub_le_sub_left v.s _
theorem v0 : a.V ≤ energy m r G H :=
  v.p.Vl.trans ((mul_le_mul_of_nonneg_left v.d.small v.p.L0.le).trans v.h)
theorem D0 : higherLoss m r G H ≤ a.D*(1-excess r G H) := by
  have t := mul_le_mul_of_nonneg_right v.p.Dl v.d.u0.le
  rw [show (1/96:ℝ)^2*(1/96:ℝ)^2 = (1/96:ℝ)^4 by ring] at t
  linarith only [v.h,v.d.loss,t]
theorem cost : Peak.cost m r G H ≤ z.dc*(a.D*(1-excess r G H)) :=
  v.d.cost_bound.trans (mul_le_mul_of_nonneg_left v.D0 v.d.p.cut.dp.le)

theorem center_low : shift m r G H w-1/96*z.Z ≤ center m r w G H := by
  rw [center,reward_eq v.d.q.f v.d.q.o]
  have h := (mul_le_of_le_one_right (zeta_nn v.d.q.f) v.d.u1).trans v.d.Z
  linarith only [h]
theorem center_pos : 0 < center m r w G H := (sub_pos.mpr (v.p.s0.trans_le v.s)).trans_le v.center_low
theorem q0 : 0 < a.G*energy m r G H := mul_pos v.p.Gp v.d.v

theorem upper_price : (1-g.B)/g.B ≤ upperDebit m r :=
  fraction (sub_le_sub_left v.d.p.band.B _)
    (up_nonneg v.d.q.f.hm (by have := v.d.q.f.hr; omega)) v.d.b0 v.d.p.band.both

theorem intercept :
    a.H-(b.S-shift m r G H w) ≤
      2*Real.sqrt (upperDebit m r*(a.G*energy m r G H))+center m r w G H := by
  have t := div_nonneg v.d.p.amin.le v.d.p.B0.le
  have u := mul_le_mul v.upper_price (mul_le_mul_of_nonneg_left v.v0 v.p.Gp.le)
    (mul_nonneg v.p.Gp.le v.p.Vp.le) (t.trans v.upper_price)
  have f : a.H-b.S+1/96*z.Z ≤ 2*Real.sqrt (upperDebit m r*(a.G*energy m r G H)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (((mul_nonneg t (mul_nonneg v.p.Gp.le v.p.Vp.le))).trans u)]
    linarith only [v.p.Ht,u]
  linarith only [f,v.center_low]

end Trial

end Test

#print axioms Test.Trial.D0
#print axioms Test.Trial.center_pos
#print axioms Test.Trial.intercept
end Erdos1020.Slice.Traces.Peak
