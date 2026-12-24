import Erdos1020General.NodePiece
import Erdos1020General.NodeCap

/-! One interval of the variance, with the label bounds required there. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
open Low.Test Peak.Test
variable {n m r : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {i : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {w : Piece ℝ} {p : Data}

structure Signs (w : Piece ℝ) : Prop where
  V : 0 ≤ w.V
  M : 0 ≤ w.M
  C : 0 ≤ w.C
  S : 0 ≤ w.S
  N : 0 ≤ w.N
  c : 0 ≤ w.c
  h : 0 ≤ w.h
  D : 0 ≤ w.D
  th : 0 ≤ w.th
  dl : 0 ≤ w.dl
  u : 0 ≤ w.u
  t : 0 ≤ w.t
  j : 0 ≤ w.j
  Y : 0 ≤ w.Y
  P : 0 ≤ w.P
  E : 0 ≤ w.E
  l : 0 ≤ w.l
  r : 0 ≤ w.r
  T0 : 0 ≤ w.T0
  W : 0 ≤ w.W
  T : 0 ≤ w.T
  be : 0 ≤ w.be
  kp : 0 ≤ w.kp
  K : 0 ≤ w.K
  km : 0 ≤ w.km
  Vy : 0 ≤ w.Vy
  s : 0 ≤ w.s
  Bf : 0 ≤ w.Bf
  ta : 0 ≤ w.ta
  a : 0 ≤ w.a
  b : 0 ≤ w.b
  w1 : 0 ≤ w.w1
  J0 : 0 ≤ w.J0
  J1 : 0 ≤ w.J1
  om : 0 ≤ w.om

structure Cell (i m r : ℕ) (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ) (w : Piece ℝ) (p : Data)
    (M T : Row n) (G : Family n) (H : Row n → ℝ) : Prop where
  d : Block i m r g z b M T G H
  a : Area g z b w
  s : Signs w
  q : Match p m r G H
  C : p.C = w.C
  lo : w.V ≤ energy m r G H
  hi : energy m r G H ≤ w.M
  mean : w.h ≤ mean (r-1) H
  label : ∀ i, label m r G H i ≤ w.S
  cube : sums m r 3 G H ≤ p.κ*sums m r 2 G H

namespace Cell
variable (c : Cell i m r g z b w p M T G H)
include c

theorem x0 : 0 < xParam m := c.d.p.band.x
theorem x1 : xParam m ≤ 1/96 := c.d.p.band.xmax
theorem vlo : w.V ≤ p.v := c.lo.trans_eq c.q.v.symm
theorem vhi : p.v ≤ w.M := c.q.v.trans_le c.hi
theorem cp : 0 < w.C := c.a.h2
theorem alo : w.t ≤ p.a := by
  rw [Data.a,c.C,le_div_iff₀ c.cp]
  exact c.a.h6.trans c.vlo
theorem ahi : p.a ≤ w.th := by
  rw [Data.a,c.C,div_le_iff₀ c.cp]
  exact c.vhi.trans c.a.h7
theorem jlo : z.Y ≤ p.j := by
  rw [c.q.j,Low.failure c.d.q.f.hr]
  apply c.d.p.ymin.trans
  exact div_le_div_of_nonneg_right (Low.factor_one m r) (Nat.cast_nonneg _)
theorem jhi : p.j ≤ w.j := by
  rw [c.q.j]
  exact (sub_le_sub_left c.d.p.band.low 1).trans c.a.h10
theorem dlo : z.Y*w.t ≤ p.d := mul_le_mul c.jlo c.alo c.a.h3.le p.jp.le
theorem dhi : p.d ≤ w.dl :=
  (mul_le_mul c.jhi c.ahi p.ap.le c.s.j).trans c.a.h12
theorem kap_low : w.C-w.dl ≤ p.κ := by rw [Data.κ,c.C]; exact sub_le_sub_left c.dhi _
theorem kap_high : p.κ ≤ w.C-z.Y*w.t := by rw [Data.κ,c.C]; exact sub_le_sub_left c.dlo _
theorem D : higherLoss m r G H ≤ w.D := by
  have h := c.d.loss
  have k : 0 ≤ g.a+(1/96:ℝ)^4-b.π := by
    have := (add_nonneg c.d.v.le c.d.D).trans h
    exact nonneg_of_mul_nonneg_left this c.d.u0
  have t := mul_le_mul_of_nonneg_left c.d.large k
  have u := c.a.h16
  rw [show (1/96:ℝ)^2*(1/96)^2 = (1/96)^4 by norm_num] at u
  linarith only [h,t,u,c.lo]
theorem D0 : 0 ≤ higherLoss m r G H := c.d.D

/-! The last-degree lower bound on the labels. -/
theorem below (j : Fin n) : -w.N ≤ Erdos1020.Slice.label m r G H j := by
  have f := c.d.q.f
  have hr := f.hr
  have hm := c.d.q.hm
  have b0 := c.d.b0
  have e0 := c.d.e0
  have u0 := c.d.u0
  have t := (f.region_caps c.d.q.o le_rfl le_rfl j).1
  refine le_trans (neg_le_neg ?_) t
  apply le_trans _ c.a.h13
  have N : siteScale n r = normF m r := by
    rw [siteScale,f.ext_eq,pop_cast f]; field_simp
  have N1 := Low.factor_one m r
  have ord := Low.ordered_weight f.hm hr
  have xb := Weights.delta_cap (by omega : 4 ≤ m) (by omega : 2 ≤ r)
  have Bh := weight_half f.hm (by omega : 2 ≤ r)
  have B0 := low_pos f.hm (by omega : 2 ≤ r)
  have yR : 1/(r:ℝ) = 1-remR r := by rw [remR,R_eq hr]; ring
  have R0 := c.d.p.band.R0
  have R1 := c.d.p.band.R1
  have x0 := c.x0
  have x1 := c.x1
  -- the bracket in units of the lower weight
  have k : upWeight m r+(lowWeight m r-lowWeight (m+1) r-siteSlope n m r)*(1-excess r G H) ≤
      lowWeight (m+1) r*(upperDebit m r*excess r G H+
        remR r*upWeight (m+1) r*(1-excess r G H)) := by
    have e : lowWeight (m+1) r*(upperDebit m r*excess r G H) = upWeight m r*excess r G H := by
      rw [upperDebit]; field_simp
    rw [mul_add,e,siteSlope,N,yR]
    have key : 1-(1-lowWeight m r*remR r)*normF m r ≤ lowWeight (m+1) r*remR r := by
      have nn : normF m r = 1+xParam m*remR r := rfl
      have p1 : lowWeight m r*remR r ≤ 1/2 := (mul_le_of_le_one_right B0.le R1).trans Bh
      have p2 := mul_le_mul_of_nonneg_right xb R0.le
      have p3 := mul_le_mul_of_nonneg_left (sub_le_sub_left p1 1) (mul_nonneg x0.le R0.le)
      have b1 : lowWeight (m+1) r ≤ 1/2 := ord.trans Bh
      have p4 : lowWeight (m+1) r*(1/(m:ℝ))^2 ≤ xParam m*(1/2) := by
        have q := mul_le_mul b1 x1 x0.le (by norm_num : (0:ℝ) ≤ 1/2)
        have q' := mul_le_mul_of_nonneg_right q x0.le
        unfold xParam at q' ⊢
        linarith only [q',x0,show 0 < 1/(m:ℝ) from x0]
      have p5 := mul_le_mul_of_nonneg_right p4 R0.le
      rw [nn]
      linarith only [p2,p3,p5]
    have a0 := up_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
    have t := mul_le_mul_of_nonneg_left key (mul_nonneg a0.le u0.le)
    have eA : upWeight m r = 1-lowWeight m r := rfl
    have ea : upWeight (m+1) r = 1-lowWeight (m+1) r := rfl
    rw [eA]
    rw [ea] at t ⊢
    linarith only [t]
  have i0 := (inflation_pos (by omega) f.within).le
  have q : negCap n m r (excess r G H) ≤ inflation n r*(upperDebit m r*excess r G H+
      remR r*upWeight (m+1) r*(1-excess r G H)) := by
    rw [negCap,div_le_iff₀ b0]
    exact (mul_le_mul_of_nonneg_left k i0).trans_eq (by ring)
  apply q.trans
  have a1 : remR r*upWeight (m+1) r ≤ g.U*(1-g.b) :=
    mul_le_mul c.d.p.band.upper (sub_le_sub_left c.d.p.band.b _)
      (up_nonneg (by omega) (by omega)) c.d.p.band.U0.le
  have ga : g.U*(1-g.b) ≤ g.a := by
    have h1 := c.d.p.band.s.al
    have b1 := c.d.p.band.b0
    have a2 := c.d.p.amax
    have : 1-g.b ≤ 1/g.b-1 := by
      rw [div_sub_one b1.ne']
      exact le_div_self a2.le b1 (by linarith only [a2])
    exact (mul_le_of_le_one_left a2.le c.d.p.band.e.u1).trans (this.trans h1)
  have a3 := mul_le_mul_of_nonneg_right a1 u0.le
  have a4 := mul_le_mul_of_nonneg_right c.d.p.band.debit e0
  have a5 := mul_le_mul_of_nonneg_left c.d.h (sub_nonneg.mpr ga)
  have a6 : 0 ≤ g.a*b.eh+g.U*(1-g.b)*(1-b.eh) :=
    add_nonneg (mul_nonneg c.d.alpha_pos.le (e0.trans c.d.h))
      (mul_nonneg (mul_nonneg c.d.p.band.U0.le c.d.p.amax.le) c.d.um.le)
  exact (mul_le_mul_of_nonneg_left (by linarith only [a3,a4,a5]) i0).trans
    (mul_le_mul_of_nonneg_right (c.d.p.infl f) a6)

theorem size (j : Fin n) : |Erdos1020.Slice.label m r G H j| ≤ w.c :=
  abs_le.mpr ⟨(neg_le_neg c.a.h15).trans (c.below j),(c.label j).trans c.a.h14⟩

end Cell

#print axioms Cell.jhi
#print axioms Cell.D
#print axioms Cell.below
#print axioms Cell.size
end Erdos1020.Slice.Traces.Peak.Nodes
