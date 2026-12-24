import Erdos1020General.LinkPriceWindow

/-! Consequences of the rank guards for actual factors. -/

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

theorem fy : 0 ≤ f.y := p.Y0.trans p.ylo
theorem Rlo : z.R ≤ f.R := by rw [p.eqR]; exact sub_le_sub_left p.yhi _
theorem Rhi : f.R ≤ z.U := by rw [p.eqR]; exact sub_le_sub_left p.ylo _
theorem R0 : 0 < f.R := p.Rp.trans_le p.Rlo
theorem Rmax : f.R ≤ 1 := p.Rhi.trans p.U1
theorem dg : 0 < f.d := p.d0.trans_le p.d
theorem du : f.d ≤ 1 := by rw [p.eqd]; exact sub_le_self 1 (mul_nonneg p.g.x0.le p.fy)
theorem Bmin : z.b₀ ≤ f.B := p.blo.trans p.g.order
theorem ulo : 0 < 1-e := sub_pos.mpr p.g.e1
theorem uhi : 1-e ≤ z.u := sub_le_sub_left p.l _
theorem aL : z.a₀ ≤ 1-f.b := sub_le_sub_left p.bhi _
theorem aH : 1-f.b ≤ z.ap := sub_le_sub_left p.blo _
theorem AL : z.A₀ ≤ 1-f.B := sub_le_sub_left p.Bhi _
theorem AH : 1-f.B ≤ 1-f.b := sub_le_sub_left p.g.order _
theorem zpos : 0 < f.zeta := (mul_pos p.g.x0 p.zp).trans_le p.zlo
theorem zcap : f.zeta ≤ z.X*z.Z := p.zhi.trans (mul_le_mul_of_nonneg_right p.x p.drift.le)
theorem xi0 : 0 < f.xi := p.g.xi.symm ▸ mul_pos p.g.x0 p.g.theta
theorem xi1 : 0 < 1-f.xi := sub_pos.mpr (p.xib.trans_lt p.xiu)
theorem guard : 2*f.x*f.theta ≤ f.B := by
  rw [mul_assoc,← p.g.xi]
  exact ((mul_le_mul_of_nonneg_left p.xib (by norm_num)).trans p.b2.le).trans p.Bmin
theorem x2 : f.x^2 ≤ z.x2 := by rw [Axis.x2]; exact (pow_le_pow_left₀ p.g.x0.le p.x 2).trans_eq (sq _)
theorem x4 : f.x^4 ≤ z.x4 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) p.x2 2).trans_eq (sq _)
theorem epos : 0 ≤ excessB f := div_nonneg (sub_nonneg.mpr p.g.order) p.g.b0.le
theorem emax : excessB f ≤ z.x2 := p.g.small.trans p.x2
theorem epsZ : excessB f ≤ f.x*(z.X*z.Z) :=
  p.eps.trans (by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p.x p.drift.le) p.g.x0.le)
theorem ratio_eq : ratio f = 1/f.b-1 := by rw [ratio,sub_div,div_self p.g.b0.ne']
theorem alL : z.al₀ ≤ ratio f := by
  rw [p.ratio_eq]
  exact sub_le_sub_right (one_div_le_one_div_of_le p.g.b0 p.bhi) _
theorem alH : ratio f ≤ z.al := by
  rw [p.ratio_eq]
  exact sub_le_sub_right (one_div_le_one_div_of_le p.bp p.blo) _
theorem alN : z.I - f.x*z.slope ≤ ratio f := by rw [p.ratio_eq]; exact p.near
theorem a1R : 1 ≤ ratio f := p.a1.trans p.alL
theorem a0R : 0 < ratio f := p.al0.trans_le p.alL
theorem alphaA : (1-f.B)/f.b ≤ z.al :=
  (div_le_div_of_nonneg_right p.AH p.g.b0.le).trans p.alH
omit p in
theorem excess_eq : (1-f.B)/f.b = ratio f-excessB f := by
  rw [ratio,excessB,← sub_div]
  ring

theorem kept_lo : z.s ≤ carry f := by
  have n : z.R-1/z.b₀ ≤ 0 := by
    have r : 1 ≤ 1/z.b₀ := (one_le_div p.bp).mpr (p.bB.trans p.B1.le)
    exact sub_nonpos.mpr (p.R1.trans r)
  have w := mul_le_mul_of_nonpos_right p.x n
  have t := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le p.bp p.Bmin) p.g.x0.le
  have y := mul_le_mul_of_nonneg_left p.Rlo p.g.x0.le
  change 1+z.X*z.R-z.X/z.b₀ ≤ f.F-f.x/f.B
  rw [p.eqF,← mul_one_div,← mul_one_div f.x]
  linarith only [w,t,y]
theorem kept_pos : 0 < carry f := p.sp.trans_le p.kept_lo
theorem kept_one : carry f ≤ 1 := by
  have q : f.R ≤ 1/f.B := p.Rmax.trans ((one_le_div p.g.B0).mpr (p.Bhi.trans p.B1.le))
  rw [carry,p.eqF,← mul_one_div]
  linarith only [mul_le_mul_of_nonneg_left q p.g.x0.le]
theorem kept_F : carry f ≤ f.F := sub_le_self _ (div_pos p.g.x0 p.g.B0).le

end Window

#print axioms Window.guard
#print axioms Window.alN
#print axioms Window.kept_lo
#print axioms Window.kept_one
end Erdos1020.Slice.LinkPrice
