import Erdos1020General.PeakView

/-! The deletion saving controls both the energy and the pressure range. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ}

namespace Block
variable (d : Block i m r g z b M T G H)
include d

theorem e0 : 0 ≤ excess r G H := d.f.e0.trans d.l
theorem e1 : excess r G H < 1 := d.h.trans_lt d.f.e1
theorem u0 : 0 < 1-excess r G H := sub_pos.mpr d.e1
theorem u1 : 1-excess r G H ≤ 1 := sub_le_self _ d.e0
theorem um : 0 < 1-b.eh := sub_pos.mpr d.f.e1
theorem small : 1-b.eh ≤ 1-excess r G H := sub_le_sub_left d.h _
theorem large : 1-excess r G H ≤ 1-b.el := sub_le_sub_left d.l _
theorem v : 0 < energy m r G H := d.p.cut.vp.trans_le (d.p.floor d.q)
theorem D : 0 ≤ higherLoss m r G H := cost_pos d.q.f G H
theorem b0 : 0 < lowWeight (m+1) r := d.p.band.b0.trans_le d.p.band.b
theorem hl : b.hl ≤ mean (r-1) H := by
  rw [d.q.o.densities.2]
  apply d.f.hl.trans
  exact mul_le_mul (sub_le_sub_left d.p.band.both _) d.small d.um.le
    (up_nonneg (by have := d.q.hm; omega) (by have := d.q.f.hr; omega))
theorem hu : mean (r-1) H ≤ b.hu := by
  rw [d.q.o.densities.2]
  exact (mul_le_mul (sub_le_sub_left d.p.band.b _) d.large d.u0.le d.p.amax.le).trans d.f.hu
theorem miss : 0 ≤ 1-b.hu := sub_nonneg.mpr d.f.h2
theorem h1 : 0 ≤ 1-mean (r-1) H := d.miss.trans (sub_le_sub_left d.hu _)

theorem saved_low : b.π ≤ saved m r H := by
  have t := (le_mul_of_one_le_right d.p.Y0 (Low.factor_one m r)).trans
    (mul_le_mul_of_nonneg_right d.p.ymin (Ordered.Sections.factor_pos m r).le)
  have f := mul_le_mul t (sub_le_sub_left d.p.band.both _) d.p.amin.le
    (mul_nonneg (by positivity) (Ordered.Sections.factor_pos _ _).le)
  exact d.f.pi.trans (mul_le_mul f (sub_le_sub_left d.hu _) d.miss
    ((mul_nonneg d.p.Y0 d.p.amin.le).trans f))
theorem saved_high : saved m r H ≤ excess r G H := left_price d.q.f d.q.o d.e1

theorem limit : ceiling m r G H ≤ b.S := by
  have a : z.Y ≤ (1+premium m r)*(1/(r:ℝ)) :=
    d.p.ymin.trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (premium_nn d.q.f.hm d.q.f.hr)))
  have l := a.trans (le_mul_of_one_le_right (d.p.Y0.trans a) (Low.factor_one m r))
  have s := mul_le_mul l (sub_le_sub_left d.hu _) d.miss (d.p.Y0.trans l)
  have w := mul_le_mul d.p.cap d.h d.e0 (sq_nonneg _)
  exact (sub_le_sub (add_le_add_right w _) s).trans d.f.su
theorem top (a : Fin n) : shift m r G H a ≤ b.S := (ceiling_le d.q.f d.q.o a).trans d.limit

theorem loss : energy m r G H+higherLoss m r G H ≤
    (g.a+(1/96:ℝ)^4-b.π)*(1-excess r G H) :=
  (total_loss d.q).trans (mul_le_mul_of_nonneg_right (sub_le_sub
    (add_le_add d.p.band.price (pow_le_pow_left₀ d.p.band.x.le d.p.band.xmax _))
    d.saved_low) d.u0.le)

theorem cost_bound : cost m r G H ≤ z.dc*higherLoss m r G H :=
  mul_le_mul_of_nonneg_right (d.p.price d.q.f) d.D

theorem c0 : 0 ≤ g.c :=
  nonneg_of_mul_nonneg_right ((lo_nonneg ..).trans (d.p.band.scale d.q.f.ground)) d.p.band.x
theorem c1 : lo r (n-r) ≤ 1/96*g.c :=
  (d.p.band.scale d.q.f.ground).trans (mul_le_mul_of_nonneg_right d.p.band.xmax d.c0)
theorem Z : zeta n m r ≤ 1/96*z.Z :=
  (d.p.drift d.q.f).trans (mul_le_mul_of_nonneg_right d.p.band.xmax d.p.Zp.le)

end Block

end Test

#print axioms Test.Block.saved_low
#print axioms Test.Block.limit
#print axioms Test.Block.loss
#print axioms Test.Block.c1
end Erdos1020.Slice.Traces.Peak
