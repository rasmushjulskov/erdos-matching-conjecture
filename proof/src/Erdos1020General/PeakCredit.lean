import Erdos1020General.PeakBalance

/-! The rate correction leaves a positive gain on the whole closed shift interval. -/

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

theorem scale_eq : lift0 n m r*rate n r =
    lo r (n-r)*(1+xParam m*(1-2*(1/(r:ℝ)))/gap m r) := by
  have f := v.d.q.f
  have d := v.d.p.band.d0
  have t := v.d.p.band.t0
  rw [lift0,rate_eq f.hm f.hr f.ground,lo_eq f.hm f.hr f.ground]
  field_simp
  rw [Ordered.Sections.R_eq f.hr,gap,gap2,xParam]
  ring

theorem k_bound :
    a.k ≤ a.K-lo r (n-r)*(1-2*(1/(r:ℝ)))*shift m r G H w/gap m r := by
  apply v.u.kl.trans
  apply sub_le_sub_left
  have t : 0 ≤ 1-2*(1/(r:ℝ)) := by linarith only [v.d.p.ymax,v.d.p.y1]
  have h : 1-2*(1/(r:ℝ)) ≤ 1-2*z.Y := by linarith only [v.d.p.ymin]
  have l := mul_le_mul v.d.c1 h t (mul_nonneg (by norm_num) v.d.c0)
  have f := mul_le_mul l v.s1 v.s0.le ((mul_nonneg (lo_nonneg ..) t).trans l)
  exact fraction f ((mul_nonneg (mul_nonneg (lo_nonneg ..) t) v.s0.le).trans f)
    v.d.p.band.s.dp v.d.p.band.d

theorem room : 0 < g.R*a.L-shift m r G H w := sub_pos.mpr (v.s1.trans_lt v.p.L1)
theorem improvement :
    g.R*a.L-shift m r G H w+xParam m*a.k ≤
      lift0 n m r*a.L + (xParam m*a.K-(1+lift0 n m r*rate n r)*shift m r G H w) := by
  have s := mul_le_mul_of_nonneg_left v.k_bound v.d.p.band.x.le
  have h := mul_le_mul_of_nonneg_right v.d.p.band.lower v.p.L0.le
  have a₀ := mul_nonneg (lo_nonneg r (n-r)) (v.room.le.trans (sub_le_sub_right h _))
  rw [v.scale_eq,lift0]
  simp only [div_eq_mul_inv] at s ⊢
  linarith only [s,h,a₀]

theorem negative :
    xParam m*a.K-(1+lift0 n m r*rate n r)*shift m r G H w ≤ 0 := by
  have u := mul_le_mul_of_nonneg_left (v.u.Kz.trans v.d.p.cut.zz) v.d.p.band.x.le
  have k := u.trans (mul_le_mul_of_nonneg_right v.d.p.band.xmax v.d.p.Zp.le)
  have h := (k.trans v.p.s0.le).trans v.s
  have p := rate_pos (by have := v.d.q.f.hr; omega) v.d.q.f.within
  exact sub_nonpos.mpr (h.trans (le_mul_of_one_le_left v.s0.le
    (le_add_of_nonneg_right (mul_nonneg v.lp.le p.le))))

theorem offer_low :
    g.b*(g.R*a.L-shift m r G H w+xParam m*a.k)*energy m r G H ≤
      a.L*offer m r w G H := by
  apply le_trans _ (mul_le_mul_of_nonneg_left v.credit v.p.L0.le)
  have k := mul_le_mul_of_nonpos_left v.h v.negative
  have h := mul_le_mul_of_nonneg_right v.improvement v.d.v.le
  have q := mul_nonneg (add_nonneg v.room.le (mul_nonneg v.d.p.band.x.le v.u.kp.le))
    v.d.v.le
  rw [mul_assoc, mul_left_comm a.L]
  refine mul_le_mul v.d.p.band.b ?_ q v.d.b0.le
  linarith only [h,k]

end Trial

end Test

#print axioms Test.Trial.scale_eq
#print axioms Test.Trial.offer_low
end Erdos1020.Slice.Traces.Peak
