import Erdos1020General.LinkPriceLocalBounds

/-! The exact offset and the two monotone comparisons entering all
three allowances for the upper estimate. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}

namespace Window
variable (p : Window z f e)
include p

theorem norm_id : f.d+f.x = f.F := by rw [p.eqd,p.eqF,p.eqR]; ring

theorem denominator : 1+f.rho = f.F/f.d := by
  have d := p.dg
  rw [p.eqρ,← p.norm_id,add_div,div_self d.ne']

theorem q_eq :
    f.q e = 1+excessB f+(ratio f-excessB f)*e*(f.d/f.F) := by
  change (f.B+(1-f.B)*e/(1+f.rho))/f.b = _
  rw [p.denominator,← excess_eq]
  have b := p.g.b0
  have n := p.g.F
  have d := p.dg
  unfold excessB
  field_simp
  ring

theorem fd : 1-z.X ≤ f.d/f.F ∧ f.d/f.F ≤ 1 := by
  constructor
  · rw [le_div_iff₀ p.g.F]
    linarith only [p.norm_id,p.x,le_mul_of_one_le_right p.Xp.le p.g.base]
  exact (div_le_one p.g.F).mpr (p.du.trans p.g.base)

theorem q : z.q e ≤ f.q e := by
  have v := mul_le_mul (mul_le_mul_of_nonneg_right p.alL p.g.e0) p.fd.1
    p.xgap.le (mul_nonneg p.a0R.le p.g.e0)
  have w := mul_le_of_le_one_left p.epos
    (mul_le_of_le_one_right p.g.e0 p.fd.2 |>.trans p.g.e1.le)
  change 1+z.al₀*(1-z.X)*e ≤ _
  rw [p.q_eq]
  linarith only [v,w]

theorem qmin : z.q z.el ≤ f.q e := by
  have w := mul_le_mul_of_nonneg_left p.l (mul_pos p.al0 p.xgap).le
  exact (add_le_add_right w 1).trans p.q

theorem mass0 : 0 < mass f e := mul_pos p.g.b1 p.ulo
theorem massL : z.a₀*(1-e) ≤ mass f e := mul_le_mul_of_nonneg_right p.aL p.ulo.le
theorem massH : mass f e ≤ z.ap*(1-e) := mul_le_mul_of_nonneg_right p.aH p.ulo.le
theorem massU : mass f e ≤ z.ap*z.u := p.massH.trans (mul_le_mul_of_nonneg_left p.uhi p.app.le)

theorem pi0 : 0 ≤ z.pi e := by
  have h := (mul_le_of_le_one_right p.app.le (sub_le_self 1 p.g.e0)).trans p.ap1
  exact mul_nonneg (mul_nonneg p.Y0 p.a0.le) (sub_nonneg.mpr h)

theorem pi : z.pi e ≤ f.pi e := by
  have c := (mul_le_of_le_one_right p.app.le (sub_le_self 1 p.g.e0)).trans p.ap1
  have w := p.ylo.trans (le_mul_of_one_le_right p.fy p.g.base)
  exact mul_le_mul (mul_le_mul w p.aL p.a0.le (mul_nonneg p.fy p.g.F.le))
    (sub_le_sub_left p.massH 1) (sub_nonneg.mpr c)
    (mul_nonneg (mul_nonneg p.fy p.g.F.le) p.g.b1.le)

theorem pi_low : z.pi z.el ≤ f.pi e := by
  have m := mul_le_mul_of_nonneg_left p.uhi p.app.le
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left m 1) (mul_nonneg p.Y0 p.a0.le)).trans p.pi

theorem size0 : 0 < f.size e :=
  add_pos_of_pos_of_nonneg p.mass0 (mul_nonneg p.g.c p.g.e0)

theorem size : f.size e ≤ z.ap*z.u+(2*z.ap-1)*z.el := by
  have w : f.C ≤ 2*z.ap-1 :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left (p.AH.trans p.aH) (by norm_num : (0:ℝ) ≤ 2)) _
  have g := mul_le_mul_of_nonneg_right w p.g.e0
  have t := mul_nonneg (sub_nonneg.mpr p.l) (sub_nonneg.mpr p.ap1)
  change mass f e+f.C*e ≤ z.ap*(1-z.el)+(2*z.ap-1)*z.el
  linarith only [p.massH,g,t]

theorem jac : 1+(2*z.A₀-1)/(z.ap*z.u+(2*z.ap-1)*z.el) ≤ 1+f.C/f.size e := by
  have t : 2*z.A₀-1 ≤ f.C :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left p.AL (by norm_num : (0:ℝ) ≤ 2)) _
  exact add_le_add_right (div_le_div₀ p.g.c t p.size0 p.size) _

end Window

#print axioms Window.q_eq
#print axioms Window.q
#print axioms Window.pi
#print axioms Window.jac
end Erdos1020.Slice.LinkPrice
