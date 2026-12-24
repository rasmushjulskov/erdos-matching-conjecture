import Erdos1020General.PeakLastLine
import Erdos1020General.LinkPriceOrdinary

/-! The last-degree charge needs only the slope conditions of the
scalar line. These are the bounds of LinkPriceMeanBound without the
fees for the wider interval. -/

noncomputable section
namespace Erdos1020.Slice.LinkPrice.Near
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
open Ordered.Sections
variable {z : Axis ℝ} {e P : ℝ} {f : Factors ℝ} {c : LineData ℝ} {v : Cap ℝ}

structure Drift (z : Axis ℝ) (c : LineData ℝ) : Prop where
  mp : 0 < c.m
  tp : 0 < c.t
  ml : c.m ≤ z.mSlope
  tl : c.t ≤ z.mSlope*z.R*z.u
  xt : c.t < c.x
  x0 : z.U*(z.al+z.u*z.coeff*z.a₀) ≤ z.s*c.x
  x1 : z.U*(z.al+z.u*z.coeff*z.ap) ≤ z.s*c.x
  mu : z.U*z.ap*z.u+z.X*c.x ≤ c.mu

open scoped Arithmetic in
def checkDrift (z : Axis Wire) (c : LineData Wire) : Check :=
  (0 <ₒ c.m) &&ₒ
  (0 <ₒ c.t) &&ₒ
  (c.m ≤ₒ z.mSlope) &&ₒ
  (c.t ≤ₒ z.mSlope*z.R*z.u) &&ₒ
  (c.t <ₒ c.x) &&ₒ
  (z.U*(z.al+z.u*z.coeff*z.a₀) ≤ₒ z.s*c.x) &&ₒ
  (z.U*(z.al+z.u*z.coeff*z.ap) ≤ₒ z.s*c.x) &&ₒ
  (z.U*z.ap*z.u+z.X*c.x ≤ₒ c.mu)

set_option maxHeartbeats 1500000 in
theorem Drift.sound (z : Axis Wire) (c : LineData Wire)
    (a : (checkDrift z c).claim) : Drift z.read c.read := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := a
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

namespace Drift
variable (d : Drift z c) (p : Window z f e)
include d p

theorem grad_bound :
    f.R/carry f*(f.d*((1-f.B)/f.b)+grad f*mass f z.el) ≤ c.x := by
  have t := signed_allowance p.a0.le p.aL p.aH p.grad_le
  have g : z.U*(z.al+z.u*max (z.a₀*z.coeff) (z.ap*z.coeff)) ≤ z.s*c.x := by
    rcases le_total (z.a₀*z.coeff) (z.ap*z.coeff) with l|l
    · rw [max_eq_right l]
      linarith only [d.x1]
    rw [max_eq_left l]
    linarith only [d.x0]
  have v := mul_le_mul_of_nonneg_left t p.u0.le
  have s := (mul_le_of_le_one_left (div_pos p.g.B1 p.g.b0).le p.du).trans p.alphaA
  have w : f.d*((1-f.B)/f.b)+grad f*mass f z.el ≤ z.al+z.u*max (z.a₀*z.coeff) (z.ap*z.coeff) := by
    change f.d*((1-f.B)/f.b)+grad f*((1-f.b)*z.u) ≤ _
    linarith only [s,v]
  have q := (div_le_div₀ p.Up.le p.Rhi p.sp p.kept_lo)
  have x0 := d.tp.trans d.xt
  rcases le_total (f.d*((1-f.B)/f.b)+grad f*mass f z.el) 0 with l|l
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_pos p.R0 p.kept_pos).le l).trans x0.le
  apply le_trans (mul_le_mul q w l (div_pos p.Up p.sp).le)
  rw [div_mul_eq_mul_div,div_le_iff₀' p.sp]
  exact g

theorem ask_left (p₀ : 0 ≤ P) (p₁ : P ≤ 1) :
    muC f z.el (mass f z.el*P) ≤ c.mu-z.X*c.t*P := by
  have x := mul_le_mul_of_nonneg_left (d.grad_bound p) p.g.x0.le
  have t : c.t ≤ effect f*f.R*z.u := by
    have ms := d.mp.le.trans d.ml
    exact d.tl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul p.effect_lo p.Rlo p.Rp.le (ms.trans p.effect_lo)) p.u0.le)
  have g := mul_le_mul_of_nonneg_right t (mul_nonneg p.g.x0.le p₀)
  have y := mul_le_mul_of_nonneg_right (mul_le_mul p.Rhi p.aH p.g.b1.le p.Up.le) p.u0.le
  have a := mul_le_of_le_one_right d.tp.le p₁
  have w := mul_le_mul_of_nonneg_right p.x (sub_nonneg.mpr (a.trans d.xt.le))
  have m := p.mean_increment z.el
  have l : muC f z.el 0 =
      f.d*f.R*f.x*((1-f.B)/f.b)/carry f+effect f*z.u*f.F := by
    simpa only [mul_zero,sub_zero,Axis.u] using Window.mean_decomp (f := f) z.el 0
  rw [l] at m
  rw [Window.mean_decomp]
  change _ + effect f*z.u*(f.F-f.x*f.R*P) ≤ _
  change _ ≤ z.U*z.ap*(1-z.el) at y
  simp only [mass,Axis.u,div_eq_mul_inv] at x g y w m ⊢
  have mu := d.mu
  dsimp only [Axis.u] at mu
  linarith only [x,g,y,w,m,mu]

theorem ask_bound (p₀ : 0 ≤ P) (p₁ : P ≤ 1) :
    muC f e (mass f e*P) ≤ c.ask z e P := by
  have g := d.ask_left p p₀ p₁
  have s : 1 ≤ f.F-f.x*f.R*P := by
    rw [p.eqF]
    linarith only [mul_le_of_le_one_right (mul_pos p.g.x0 p.R0).le p₁]
  have w := d.ml.trans p.effect_lo
  have t := mul_le_mul_of_nonneg_right
    (w.trans (le_mul_of_one_le_right (d.mp.le.trans w) s)) (sub_nonneg.mpr p.l)
  rw [Window.mean_decomp] at g
  rw [Window.mean_decomp,LineData.ask]
  linarith only [g,t]

end Drift

theorem exclude {a₁ P : ℝ} (u : CheckedStart z c a₁) (d : Drift z c) (l : Line z v c)
    (p : Window z f e) (p₀ : 0 ≤ P) (p₁ : P ≤ 1) (high : a₁ ≤ e) :
    0 < c.base z e+P*(z.floor e P-c.ask z e P) := by
  have h := p.floor_increase high p₀
  have r := mul_nonneg (mul_pos p.Xp d.tp).le p₀
  have v := mul_le_mul_of_nonneg_left high d.mp.le
  have w := mul_le_mul_of_nonneg_left high l.dp.le
  have b₁ : 0 < c.base z e+z.floor e P-c.ask z e P := by
    have t := u.test
    unfold LineData.base at t ⊢
    unfold LineData.ask
    linarith only [t,h,r,v,w]
  have q := l.positive p.l
  have y := mul_le_of_le_one_right q.le p₁
  rcases p₀.eq_or_lt with k|k
  · rw [← k,zero_mul,add_zero]
    exact q
  linarith only [mul_pos k b₁,y]

#print axioms Drift.sound
#print axioms Drift.ask_bound
#print axioms exclude
end Erdos1020.Slice.LinkPrice.Near
