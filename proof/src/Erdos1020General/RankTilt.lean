import Erdos1020General.RankEdges

/-! The two prices for the final coordinate use the same tilt at the largest reciprocal matching size. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test
namespace Test

open Ordered.Sections
variable {i j : ℕ} {g : Gauge ℝ}

theorem tilt_mono {b R₀ x y : ℝ} (hb : 0 < b) (b1 : 2*b ≤ 1) (hr : 0 < R₀)
    (r1 : R₀ ≤ 1) (x0 : 0 < x) (xy : x ≤ y) :
    (1+y*R₀)*(b*(1+y*R₀)-y) ≤ (1+x*R₀)*(b*(1+x*R₀)-x) := by
  have t := mul_le_of_le_one_right hb.le r1
  have a : 0 ≤ 1-2*b*R₀ := by linarith only [t,b1]
  have z : 0 ≤ 1-b*R₀ := by linarith only [t,b1,hb]
  have f := mul_nonneg (sub_nonneg.mpr xy) (add_nonneg a
    (mul_nonneg (mul_nonneg (add_nonneg x0.le (x0.trans_le xy).le) hr.le) z))
  linarith only [f]

namespace InBand
variable (p : InBand i m r g)
include p

theorem floor_tilt : g.z ≤ tiltRate m r := by
  have k := p.e.rp
  have u := p.x
  have e := p.b0
  have j := p.lower.trans p.R1
  have b : g.b ≤ lowWeight m r := p.b.trans (ordered_weight p.hm' p.hr)
  have f : 1+xParam m*g.R ≤ normF m r :=
    add_le_add_right (mul_le_mul_of_nonneg_left p.lower p.x.le) 1
  have c := mul_le_mul b f (by positivity) (p.b0.trans_le b).le
  have t := tilt_mono e (by linarith only [p.e.be,p.e.b1]) k j u p.xmax
  have w : 0 ≤ g.b*(1+xParam m*g.R)-xParam m := sub_nonneg.mpr
    ((p.xmax.trans p.e.bp).trans (le_mul_of_one_le_right p.b0.le
      (le_add_of_nonneg_right (by positivity))))
  have y := mul_le_mul f (sub_le_sub c (le_refl (xParam m))) w
    (Ordered.Sections.factor_pos _ _).le
  have z := mul_nonneg (show 0 ≤ 1+xParam m*g.R by positivity) w
  refine p.s.zt.trans ?_
  rw [tiltRate,mul_assoc (1-g.U),mul_assoc (1/(r:ℝ))]
  exact (mul_le_mul_of_nonneg_left t (sub_nonneg.mpr p.e.u1)).trans
    (mul_le_mul p.ys y z (by positivity))

theorem reduction : g.f ≤ 1-xParam m^2 :=
  p.s.fx.trans (sub_le_sub_left (pow_le_pow_left₀ p.x.le p.xmax 2) _)

theorem one_ratio : 1-eMin (m+1) r ≤ 1-(1-g.U)*g.E := sub_le_sub_left p.left _

theorem upper_price {h h₁ : ℝ} (h0 : 0 ≤ h) (hh : h ≤ h₁) (h1 : h₁ ≤ 1) :
    singleCap m r h ≤ (1+1/96)*(1+(1/96)^2-(1-g.U)*(1-h₁)) := by
  have a := mul_le_mul p.ys (sub_le_sub_left hh 1) (sub_nonneg.mpr h1) (by positivity)
  have d := sub_le_sub (add_le_add_right (pow_le_pow_left₀ p.x.le p.xmax 2) 1) a
  have w : 0 ≤ 1+xParam m^2-1/(r:ℝ)*(1-h) := by
    have j : 1/(r:ℝ) ≤ 1 := p.yt.trans (sub_le_self _ p.e.rp.le)
    linarith only [j,sq_nonneg (xParam m),mul_nonneg (show (0:ℝ) ≤ 1/r by positivity) h0]
  exact mul_le_mul (add_le_add_right p.xmax 1) d w (by norm_num)
end InBand

end Test

#print axioms Test.tilt_mono
#print axioms Test.InBand.floor_tilt
#print axioms Test.InBand.upper_price
end Erdos1020.Slice.Traces.Low
