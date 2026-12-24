import Erdos1020General.NodeCharge

/-! The two estimates of the income contradict each other on every accepted interval. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
open Low.Test Peak.Test
variable {n m r k : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {i : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {w : Piece ℝ} {p : Data}

namespace Cell
variable (c : Cell i m r g z b w p M T G H) (e : Errors g z b w) (v : Values p k w)
include c

theorem h0 : 0 < Slice.mean (r-1) H := c.a.h4.trans_le c.mean

theorem norm_le : norm m r G H ≤ g.B*(w.M+(1/96)^2*w.D) := by
  have xx := pow_le_pow_left₀ c.x0.le c.x1 2
  exact mul_le_mul c.d.p.band.both (add_le_add c.hi (mul_le_mul xx c.D c.D0 (by positivity)))
    (add_nonneg c.v0.le (mul_nonneg (sq_nonneg _) c.D0)) c.d.p.B0.le

theorem at_zero (hk : 3 ≤ k) (f : Close g z b w) : w.J0 ≤ p.phi k 0 := by
  have t := p.head hk (le_refl (0:ℝ)) c.a.h3.le c.alo c.ahi c.d.p.Y0 c.jlo c.dhi
  rw [c.C] at t
  exact f.h1.trans t

theorem at_mean (hk : 3 ≤ k) (f : Close g z b w) :
    w.J1 ≤ p.phi k (norm m r G H/Slice.mean (r-1) H) := by
  have t := p.head hk c.s.w1 c.a.h3.le c.alo c.ahi c.d.p.Y0 c.jlo c.dhi
  rw [c.C] at t
  have u : norm m r G H/Slice.mean (r-1) H ≤ w.w1 := by
    rw [div_le_iff₀ c.h0]
    exact (c.norm_le.trans f.h0).trans (mul_le_mul_of_nonneg_left c.mean c.s.w1)
  exact (f.h2.trans t).trans (p.phi_le k (p.safe (div_nonneg (norm0 c.d.q) c.h0.le)) u)

include v

theorem price_le (hk : 3 ≤ k) (f : Close g z b w) : ceiling p k m r G H ≤ g.B*w.C*w.P+
    xParam m*(w.P/w.t*(g.c*(1/(16*g.b)+1/95*(g.B*w.D)))-
      z.Z₀*(1-b.eh)*((1-g.B)*b.el*w.J0+w.h*w.J1)) := by
  have x0 := c.x0
  have x1 := c.x1
  have F0 := (p.phi_pos k (p.safe (le_refl (0:ℝ)))).le
  have B0 := c.d.b0
  have B1 := c.d.p.band.both
  have b0 := c.d.p.band.b0
  have main : p.phi k 0*(lowWeight (m+1) r*energy m r G H) ≤ g.B*w.C*w.P := by
    have t : p.phi k 0*energy m r G H = w.C*(p.a*p.phi k 0) := by
      rw [← c.q.v,Data.a,c.C]
      have := c.cp.ne'
      field_simp
    have u := mul_le_mul B1 (t.trans_le (mul_le_mul_of_nonneg_left v.P c.cp.le))
      (mul_nonneg F0 c.v0.le) c.d.p.B0.le
    linarith only [u]
  have cap : p.phi k 0 ≤ w.P/w.t := by
    rw [le_div_iff₀ c.a.h3]
    exact (mul_le_mul_of_nonneg_left c.alo F0).trans ((mul_comm _ _).trans_le v.P)
  have sq : squarePrice (xParam m) (Slice.lo r (n-r)) (lowWeight (m+1) r) (higherLoss m r G H) ≤
      xParam m*(g.c*(1/(16*g.b)+1/95*(g.B*w.D))) := by
    have xm : 0 < 1-xParam m := by linarith only [x1]
    have f1 : xParam m/(1-xParam m) ≤ 1/95 := by rw [div_le_iff₀ xm]; linarith only [x1]
    have f0 : 0 ≤ xParam m/(1-xParam m) := (div_pos x0 xm).le
    have a1 : 1/(16*lowWeight (m+1) r) ≤ 1/(16*g.b) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left c.d.p.band.b (by norm_num))
    have a2 := mul_le_mul f1 (mul_le_mul B1 c.D c.D0 c.d.p.B0.le) (mul_nonneg B0.le c.D0)
      (by norm_num)
    have a3 : 0 ≤ 1/(16*lowWeight (m+1) r)+xParam m/(1-xParam m)*(lowWeight (m+1) r*
        higherLoss m r G H) := add_nonneg (by positivity) (mul_nonneg f0 (mul_nonneg B0.le c.D0))
    have t := mul_le_mul (c.d.p.band.scale c.d.q.f.ground) (add_le_add a1 a2) a3
      (mul_nonneg x0.le c.d.c0)
    unfold squarePrice
    linarith only [t]
  have sq0 : 0 ≤ xParam m*(g.c*(1/(16*g.b)+1/95*(g.B*w.D))) :=
    mul_nonneg x0.le (mul_nonneg c.d.c0 (add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (mul_nonneg c.d.p.B0.le c.s.D))))
  have s1 := (mul_le_mul_of_nonneg_left sq F0).trans (mul_le_mul_of_nonneg_right cap sq0)
  have up : 1-g.B ≤ upWeight m r := sub_le_sub_left c.d.p.band.B _
  have q1 := mul_le_mul (c.at_zero hk f)
    (mul_le_mul up c.d.l c.d.f.e0 (c.d.p.amin.le.trans up))
    (mul_nonneg c.d.p.amin.le c.d.f.e0) F0
  have q2 := mul_le_mul c.mean (c.at_mean hk f) c.s.J1 c.h0.le
  have q := add_le_add q1 q2
  have q0 : 0 ≤ w.J0*((1-g.B)*b.el)+w.h*w.J1 := add_nonneg
    (mul_nonneg c.s.J0 (mul_nonneg c.d.p.amin.le c.d.f.e0)) (mul_nonneg c.s.h c.s.J1)
  have u := mul_le_mul_of_nonpos_left q (u_neg c.d.q.f c.d.q.o)
  have u' := mul_le_mul_of_nonneg_right c.d.mu q0
  unfold ceiling
  dsimp only
  linarith only [main,s1,u,u']

theorem impossible (hk : 3 ≤ k) (e : Errors g z b w) (f : Close g z b w) : False := by
  have t := necessary c.d.q c.q k (c.sampling e) (c.costs e) c.h0
  have u := c.price_le v hk f
  have x0 := c.x0.le
  have x1 := c.x1
  have P0 : 0 ≤ g.B*w.C*w.P := mul_nonneg (mul_nonneg c.d.p.B0.le c.s.C) c.s.P
  have g0 : 0 < 1-w.E := pos_of_mul_pos_right (P0.trans_lt f.h4) c.s.h
  have low := mul_le_mul c.mean (sub_le_sub_left v.E 1) g0.le c.h0.le
  have q := mul_le_mul_of_nonneg_left f.h3 x0
  have b1 := c.moment_le e v
  have b2 := c.linear_le e v
  have b3 := c.square_le e v
  unfold lower at t
  have all : w.h*(1-w.E) ≤ g.B*w.C*w.P+xParam m*w.X := by
    linarith only [t,u,low,q,b1,b2,b3]
  rcases le_total w.X 0 with s|s
  · linarith only [all,f.h4,mul_nonpos_of_nonneg_of_nonpos x0 s]
  · linarith only [all,f.h5,mul_le_mul_of_nonneg_right x1 s]

end Cell

#print axioms Cell.at_mean
#print axioms Cell.price_le
#print axioms Cell.impossible
end Erdos1020.Slice.Traces.Peak.Nodes
