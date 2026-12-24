import Erdos1020General.LinkPriceBase

/-! Dependence of the lower comparison on the excess and the fraction
of the lower mass running through the final label. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}
variable {b : Fees ℝ}
variable {c : LineData ℝ} {P : ℝ}

def effect (f : Factors ℝ) :=
  f.d*f.R*((f.B-2*f.x*f.theta)/f.b)*(1-f.b)/carry f

def grad (f : Factors ℝ) :=
  1/f.B-f.F*f.y-2*f.d*f.F*f.theta/f.b+f.d*f.F*(excessB f/f.x)

namespace Window
variable (p : Window z f e)
include p

theorem effect_lo : z.mSlope ≤ effect f := by
  have t : 2*z.xi/z.b₀ ≤ 1 := (div_le_one p.bp).mpr p.b2.le
  have h : 2*f.x*f.theta/f.b ≤ 2*z.xi/z.b₀ := by
    rw [mul_assoc,← p.g.xi]
    exact div_le_div₀ (by have := p.xip; positivity)
      (mul_le_mul_of_nonneg_left p.xib (by norm_num)) p.bp p.blo
  have y : 1-2*z.xi/z.b₀ ≤ (f.B-2*f.x*f.theta)/f.b := by
    rw [sub_div]
    exact sub_le_sub ((one_le_div p.g.b0).mpr p.g.order) h
  have a := mul_le_mul p.Rlo p.d p.d0.le p.R0.le
  rw [Axis.mSlope,effect,mul_comm f.d]
  exact (mul_le_mul (mul_le_mul a y (sub_nonneg.mpr t) (mul_pos p.R0 p.dg).le)
    p.aL p.a0.le (mul_nonneg (mul_pos p.R0 p.dg).le ((sub_nonneg.mpr t).trans y))).trans
      (le_div_self (mul_nonneg (mul_nonneg (mul_pos p.R0 p.dg).le
        ((sub_nonneg.mpr t).trans y)) p.g.b1.le) p.kept_pos p.kept_one)

omit p in
theorem mean_decomp (u v : ℝ) :
    muC f u (mass f u*v) =
      f.d*f.R*f.x*((1-f.B)/f.b)/carry f+effect f*(1-u)*(f.F-f.x*f.R*v) := by
  unfold muC effect off mass
  ring

theorem mean_increment (u : ℝ) :
    muC f u 0 = f.R*mass f u+
      f.x*f.R/carry f*(f.d*((1-f.B)/f.b)+grad f*mass f u) := by
  have b := p.g.b0
  have B := p.g.B0
  have x := p.g.x0
  have s := p.kept_pos
  rw [muC,off,mul_zero,sub_zero]
  unfold grad excessB
  field_simp
  rw [carry,p.eqd]
  field_simp
  ring

theorem grad_le : grad f ≤ z.coeff := by
  have t := one_div_le_one_div_of_le p.bp p.Bmin
  have w := p.ylo.trans (le_mul_of_one_le_left p.fy p.g.base)
  have th := mul_le_mul (mul_le_mul_of_nonneg_left p.d (by norm_num : (0:ℝ) ≤ 2)) p.thL
    p.th0.le (mul_pos (by norm_num) p.dg).le
  have v := div_le_div₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) p.dg) p.g.theta).le
    th p.g.b0 p.bhi
  have g : 2*f.d*f.theta/f.b ≤ 2*f.d*f.F*f.theta/f.b :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_pos (by norm_num) p.dg).le p.g.base) p.g.theta.le) p.g.b0.le
  have q := (mul_le_of_le_one_left p.g.F.le p.du).trans p.F
  have l := mul_le_mul q ((div_le_iff₀' p.g.x0).mpr p.epsZ)
    (div_nonneg p.epos p.g.x0.le) p.fp.le
  unfold grad Axis.coeff
  linarith only [t,w,v,g,l]

end Window

#print axioms Window.effect_lo
#print axioms Window.mean_decomp
#print axioms Window.mean_increment
#print axioms Window.grad_le
end Erdos1020.Slice.LinkPrice
