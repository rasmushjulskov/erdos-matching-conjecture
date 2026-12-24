import Erdos1020General.LinkPriceFees

/-! The roof is clipped at zero. This also covers any portion of the
excess interval where the first variance comparison alone suffices. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}
variable {b : Fees ℝ}

def Fees.top (b : Fees ℝ) (z : Axis ℝ) (e : ℝ) := max 0 (b.roof z e)

namespace Window
variable (p : Window z f e) (v : CheckedFees z b)
include p

theorem roof_drift :
    f.zeta*(1+(1+2*excessB f)*e) ≤ f.x*z.drift e := by
  have g : 0 ≤ 1+(1+2*excessB f)*e :=
    add_nonneg zero_le_one (mul_nonneg (add_nonneg zero_le_one
      (mul_nonneg (by norm_num) p.epos)) p.g.e0)
  rw [Axis.drift,← mul_assoc]
  exact mul_le_mul p.zhi (add_le_add_right
    (mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_left p.emax (by norm_num)) _) p.g.e0) _)
    g (mul_pos p.g.x0 p.drift).le

theorem drift_nn : 0 ≤ z.drift e :=
  (mul_nonneg p.drift.le (add_nonneg zero_le_one
    (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) (p.epos.trans p.emax))) p.g.e0)))

include v

theorem fee_ceil : allowance f e-credit f e b.G ≤ z.ceil e := by
  have u := p.roof_drift.trans (mul_le_mul_of_nonneg_right p.x p.drift_nn)
  have d := div_nonneg (mul_nonneg p.g.x0.le v.gamma) p.g.b0.le
  unfold allowance credit Axis.ceil
  linarith only [p.alH,p.x4,p.pi,p.q,u,d]

theorem fee_roof : allowance f e-credit f e b.G ≤ (1-f.x^2)*b.top z e := by
  have f₁ : 0 ≤ 1-z.x2 := sub_nonneg.mpr ((mul_le_of_le_one_left p.Xp.le p.xp1.le).trans p.xp1.le)
  refine (p.fee_ceil v).trans ((v.ceiling p.l p.h).trans ?_)
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) f₁).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left p.x2 1) (le_max_left _ _))

theorem fee_cost : (e-f.pi e)*b.top z e ≤ b.H^2 := by
  rw [Fees.top]
  rcases le_total (b.roof z e) 0 with l|l
  · rw [max_eq_left l,mul_zero]
    exact sq_nonneg _
  rw [max_eq_right l]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left p.pi e) l).trans (v.parabola_bound p.l)

theorem top_cap : b.top z e ≤ b.T :=
  max_le v.T0.le (sub_le_self _ (mul_nonneg v.d0.le (sub_nonneg.mpr p.l)))

theorem fee_dist : f.x^2*b.top z e+(1-e)*f.zeta^2 ≤ 4*f.q e*f.x*b.w := by
  have u := mul_le_mul p.uhi (pow_le_pow_left₀ p.zpos.le p.zhi 2)
    (sq_nonneg _) p.u0.le
  have w := mul_le_mul_of_nonneg_left (p.top_cap v) (sq_nonneg f.x)
  have d := add_nonneg v.T0.le (mul_nonneg p.u0.le (sq_nonneg z.Z))
  have g := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right p.x d).trans v.dist) p.g.x0.le
  have t := mul_le_mul_of_nonneg_right p.qmin (mul_nonneg p.g.x0.le v.w)
  linarith only [u,w,g,t]

end Window

#print axioms Window.fee_roof
#print axioms Window.fee_cost
#print axioms Window.fee_dist
end Erdos1020.Slice.LinkPrice
