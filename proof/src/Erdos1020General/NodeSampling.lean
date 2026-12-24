import Erdos1020General.NodeCell

/-! The tested numbers control the second and third moment errors and the two linear costs. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
open Low.Test Peak.Test
variable {n m r : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {i : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {w : Piece ℝ} {p : Data}

theorem lower_ratio (f : Frame m r M T) :
    kap n (r-1:ℕ) = remR r/gap m r*kap n r := by
  have hr := f.hr
  have hm := f.hm
  have e : (n:ℝ) = m*r+r-1 := by
    have := f.ext_eq
    unfold extensions at this
    linarith only [this]
  have r0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have mr : (1:ℝ) < m*r := by exact_mod_cast (show 1 < m*r by nlinarith)
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have n0 : (0:ℝ) < n := by rw [e]; linarith
  have n2 : (0:ℝ) < n-1 := by rw [e]; linarith
  have g0 : (0:ℝ) < m*r-1 := by linarith
  rw [kap,kap,remR,Ordered.Sections.R,gap,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  have a : (n:ℝ)-(r-1) = m*r := by rw [e]; ring
  have b : (n:ℝ)-r = m*r-1 := by rw [e]; ring
  rw [a,b,show 1-1/(m:ℝ)*(1/(r:ℝ)) = (m*r-1)/(m*r) by field_simp]
  field_simp
  rw [mul_div_cancel_right₀ _ (show (r:ℝ)*m-1 ≠ 0 by rw [mul_comm]; exact g0.ne')]

theorem lower_energy (f : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    lowEnergy m r G H = remR r/gap m r*energy m r G H := by
  rw [lower_sum,lower_ratio f,energy_sum,mul_assoc]

theorem share_sums (f : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    share m r*sums m r 2 G H = (1-inclusion m r)*(inflation n r*energy m r G H) := by
  rw [sums_spread f,← mul_assoc,share_total f,spread_eq f,Low.failure f.hr]
  ring

namespace Cell
variable (c : Cell i m r g z b w p M T G H)
include c

theorem v0 : 0 < energy m r G H := c.d.v
theorem infl1 : 1 ≤ inflation n r := (normF_infl c.d.q.f).2
theorem infl : inflation n r ≤ z.f := c.d.p.infl c.d.q.f
theorem f0 : 0 < z.f := one_pos.trans_le (c.infl1.trans c.infl)
theorem low0 : 0 ≤ lowEnergy m r G H := by
  rw [lower_energy c.d.q.f]
  exact mul_nonneg (div_nonneg c.d.p.band.R0.le c.d.p.band.d0.le) c.v0.le
theorem low1 (e : Errors g z b w) : lowEnergy m r G H ≤ w.Vy := by
  rw [lower_energy c.d.q.f,div_mul_eq_mul_div]
  exact (div_le_div₀ (mul_nonneg c.d.p.band.U0.le c.s.M)
    (mul_le_mul c.d.p.band.upper c.hi c.v0.le c.d.p.band.U0.le) c.d.p.band.s.dp c.d.p.band.d).trans e.h8
theorem spread_low : z.Y*w.V ≤ spreadSq n m r G H := by
  rw [spread_eq c.d.q.f,mul_assoc]
  exact mul_le_mul c.d.p.ymin (c.lo.trans (le_mul_of_one_le_left c.v0.le c.infl1)) c.s.V
    (by positivity)

theorem share_low : 0 < share m r := share_pos c.d.q.f
theorem share_high : share m r ≤ 1/96*z.y :=
  mul_le_mul c.x1 c.d.p.ymax (by positivity) (by norm_num)
theorem c0 : 0 ≤ w.c := c.s.c
theorem drift0 : 0 ≤ drift m r w.c := mul_nonneg (mul_nonneg c.share_low.le (Nat.cast_nonneg _)) c.c0
omit c in
theorem drift_eq : drift m r w.c = xParam m*remR r*w.c := by
  rw [drift,share,remR,Ordered.Sections.R]; ring
theorem drift_high : drift m r w.c ≤ 1/96*g.U*w.c := by
  rw [drift_eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul c.x1 c.d.p.band.upper c.d.p.band.R0.le
    (by norm_num)) c.c0
theorem centre_low : z.Y*w.V ≤ share m r*sums m r 2 G H := by
  rw [share_sums c.d.q.f,← c.q.j]
  exact mul_le_mul c.jlo (c.lo.trans (le_mul_of_one_le_left c.v0.le c.infl1)) c.s.V p.jp.le
theorem centre_high : share m r*sums m r 2 G H ≤ w.j*z.f*w.M := by
  rw [share_sums c.d.q.f,← c.q.j,← mul_assoc]
  exact mul_le_mul (mul_le_mul c.jhi c.infl (zero_le_one.trans c.infl1) c.s.j) c.hi c.v0.le
    (mul_nonneg c.s.j c.f0.le)

/-! The quadratic multiplying a label has its extrema at the endpoints and at its vertex. -/
theorem factor (e : Errors g z b w) (j : Fin n) :
    |Slice.label m r G H j^2-p.κ*Slice.label m r G H j-3*(share m r*sums m r 2 G H)| ≤ w.Bf := by
  let a := Slice.label m r G H j
  have a0 : -w.N ≤ a := c.below j
  have a1 : a ≤ w.S := c.label j
  have k0 := c.kap_low
  have k1 := c.kap_high
  have g0 := c.centre_low
  have g1 := c.centre_high
  have k2 : p.κ^2 ≤ w.km^2 := sq_le_sq' (by linarith only [k0,e.h6]) (k1.trans e.h7)
  change |a^2-p.κ*a-_| ≤ _
  rw [abs_le]
  constructor
  · linarith only [sq_nonneg (a-p.κ/2),k2,g1,e.h11]
  · have t : a^2-p.κ*a ≤ max (w.N^2+p.κ*w.N) (w.S^2-p.κ*w.S) := by
      rcases le_total 0 (a-w.N-p.κ) with u|u
      · refine le_max_of_le_right ?_
        have := mul_nonneg (sub_nonneg.mpr a1) (show 0 ≤ w.S+a-p.κ by linarith only [u,a1,a0,c.s.N,c.s.S])
        linarith only [this]
      · refine le_max_of_le_left ?_
        have := mul_nonneg (show 0 ≤ a+w.N by linarith only [a0]) (neg_nonneg.mpr u)
        linarith only [this]
    have u : max (w.N^2+p.κ*w.N) (w.S^2-p.κ*w.S) ≤ w.Bf+3*(z.Y*w.V) := by
      apply max_le
      · linarith only [mul_le_mul_of_nonneg_right k1 c.s.N,e.h12]
      · linarith only [mul_le_mul_of_nonneg_right k0 c.s.S,e.h13]
    linarith only [t,u,g0]

theorem sampling (e : Errors g z b w) : Sampling p m r G H w.c w.s w.ta := by
  have hr := c.d.q.f.hr
  have hn := c.d.q.f.within
  refine ⟨c.size,c.s.s,c.s.ta,c.cube,?_,?_⟩
  · apply le_trans _ e.h10
    exact mul_le_mul (sub_le_sub_left c.spread_low _) (c.low1 e) c.low0 e.h9
  · apply le_trans _ e.h14
    have t := weighted_spread (t := r-1) (by omega) (by omega)
      (c := Slice.label m r G H) (g := fun j => Slice.label m r G H j^2-
        p.κ*Slice.label m r G H j-3*(share m r*sums m r 2 G H)) (c.factor e)
    exact t.trans (mul_le_mul_of_nonneg_left (c.low1 e) (sq_nonneg _))

theorem costs (e : Errors g z b w) : Costs m r G H w.a w.b := by
  refine ⟨c.s.a,c.s.b,?_,?_⟩
  · apply le_trans _ e.h15
    have a0 : 0 ≤ upperDebit m r := c.d.price_pos.le
    have a1 := pow_le_pow_left₀ a0 c.d.p.band.debit 2
    have t : energy m r G H*((upWeight m r/lowWeight (m+1) r)^2-energy m r G H) ≤
        g.a^2*g.a^2/4 := by
      have k := mul_le_mul a1 a1 (sq_nonneg _) (sq_nonneg _)
      change energy m r G H*(upperDebit m r^2-_) ≤ _
      linarith only [k,sq_nonneg (energy m r G H-upperDebit m r^2/2)]
    have u : remR r/gap m r ≤ g.U/g.d :=
      div_le_div₀ c.d.p.band.U0.le c.d.p.band.upper c.d.p.band.s.dp c.d.p.band.d
    exact (mul_le_mul_of_nonneg_left t (div_pos c.d.p.band.R0 c.d.p.band.d0).le).trans
      (mul_le_mul_of_nonneg_right u (by positivity))
  · apply le_trans _ e.h16
    have xx := pow_le_pow_left₀ c.x0.le c.x1 2
    have t := mul_le_mul xx c.D c.D0 (by positivity)
    exact mul_le_mul c.hi (add_le_add c.hi t)
      (add_nonneg c.v0.le (mul_nonneg (sq_nonneg _) c.D0)) c.s.M

end Cell

#print axioms lower_energy
#print axioms Cell.factor
#print axioms Cell.sampling
#print axioms Cell.costs
end Erdos1020.Slice.Traces.Peak.Nodes
