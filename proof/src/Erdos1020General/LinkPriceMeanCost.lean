import Erdos1020General.LinkPriceBurden
import Erdos1020General.LinkPriceShiftBounds

/-! The two through-label losses are bounded jointly. In the through
variance the square of the mean shift cancels the leading q² term. -/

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
variable {u : Tariff ℝ}
variable {d : Burden ℝ}

namespace Window
variable (p : Window z f e)
include p

omit p in
theorem level : f.mu e/f.b = ratio f-excessB f*e := by
  change (1-f.B+(f.B-f.b)*(1-e))/f.b = _
  unfold ratio excessB
  ring

theorem mean_low : 5/8 ≤ f.mu e := by
  change 5/8 ≤ 1-f.B+(f.B-f.b)*(1-e)
  linarith only [p.Bhi,p.Bu,mul_nonneg (sub_nonneg.mpr p.g.order) p.ulo.le]

theorem min_mass (h : e ≤ 27/100) : z.h ≤ mass f e :=
  (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) p.a0.le).trans p.massL

theorem min_pos : 0 < z.h := mul_pos p.a0 (by norm_num : (0:ℝ) < 1-27/100)

theorem deficit_floor (p₁ : P ≤ 1) (h : e ≤ 27/100) :
    (1-z.B*z.U)*z.b₀*z.R*z.h*(1-P)/(z.b*z.b) ≤ deficit f e (mass f e*P)/f.b^2 := by
  have u := sub_le_sub_left (mul_le_mul p.Bhi p.Rhi p.R0.le p.Bp.le) 1
  have t := mul_le_mul p.Bmin p.Rlo p.Rp.le p.g.B0.le
  have g : 0 < 1-z.B*z.U := p.th0
  have a := mul_le_mul u t (mul_pos p.bp p.Rp).le (g.le.trans u)
  have f₁ := mul_le_mul a (p.min_mass h) p.min_pos.le ((mul_pos g (mul_pos p.bp p.Rp)).le.trans a)
  have v := mul_le_mul_of_nonneg_right f₁ (sub_nonneg.mpr p₁)
  have w : (1-z.B*z.U)*z.b₀*z.R*z.h*(1-P) ≤ deficit f e (mass f e*P) := by
    have d := mul_le_mul_of_nonneg_right p.g.base
      (mul_nonneg ((mul_pos (mul_pos g (mul_pos p.bp p.Rp)) p.min_pos).le.trans f₁)
        (sub_nonneg.mpr p₁))
    unfold deficit
    linarith only [v,d]
  have z₀ := mul_nonneg (mul_pos (mul_pos (mul_pos g p.bp) p.Rp) p.min_pos).le (sub_nonneg.mpr p₁)
  exact div_le_div₀ (z₀.trans w) w (pow_pos p.g.b0 _) ((pow_le_pow_left₀ p.g.b0.le p.bhi 2).trans_eq (sq _))

theorem chi_expand (t v : ℝ) :
    chiMax f e t v = ratio f+(ratio f-1)*(excessB f*e+v)+f.rho*v^2-
      excessB f*e*(excessB f*e+2*v)-deficit f e t/f.b^2 := by
  rw [chiMax]
  rw [level,show 1/f.b = ratio f+1 by linarith only [p.ratio_eq]]
  ring

theorem bound0 (p₀ : 0 ≤ P) : z.bound P ≤ z.bound 0 := by
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left p₀ _) (mul_pos p.Up p.app).le)
    (by norm_num : (0:ℝ) ≤ 1-27/100)) _

theorem chi_bound {v : ℝ} (p₀ : 0 ≤ P) (p₁ : P ≤ 1) (h : e ≤ 27/100)
    (v₀ : 0 ≤ v) (v₁ : v ≤ z.bound P) :
    chiMax f e (mass f e*P) v ≤ z.chi P := by
  have w : 0 ≤ excessB f*e := mul_nonneg p.epos p.g.e0
  have y := (mul_le_of_le_one_right p.epos p.g.e1.le).trans p.emax
  have a := mul_le_mul (sub_le_sub_right p.alH 1) (add_le_add y v₁)
    (add_nonneg w v₀) (sub_nonneg.mpr (p.a1R.trans p.alH))
  have b := mul_le_mul (mul_le_mul p.rhoH (v₁.trans (p.bound0 p₀)) v₀ p.rho.le) v₁
    v₀ (mul_nonneg p.rho.le (v₀.trans (v₁.trans (p.bound0 p₀))))
  have u := mul_nonneg w (add_nonneg w (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) v₀))
  rw [p.chi_expand,Axis.chi]
  linarith only [u,a,b,p.alH,p.deficit_floor p₁ h]

end Window

#print axioms Window.mean_low
#print axioms Window.deficit_floor
#print axioms Window.chi_expand
#print axioms Window.chi_bound
end Erdos1020.Slice.LinkPrice
