import Erdos1020General.LinkPriceCancellation

/-! Termwise bounds after cancellation. The leading reciprocal is kept
outside this comparison. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}

def Axis.row {α : Type} [OfNat α 0] [OfNat α 1] [OfNat α 2] [OfNat α 3] [OfNat α 10] [Add α] [Sub α] [Mul α] [Div α] (z : Axis α) (e : α) :=
  0 - (z.y*(z.al*z.al)*(e+z.b*z.U*(1-e))) - (z.al*z.al)*z.U*z.th*(1-e)
  -z.X*z.Z*(z.al*(1-z.R*z.a₀*(1-e))+1-e*z.d/z.F)
  +z.al₀*e/z.F+z.th₀*z.q e

namespace Window
variable (p : Window z f e)
include p

theorem h1 : mass f e ≤ 1 :=
  p.massU.trans ((mul_le_of_le_one_left p.u0.le p.ap1).trans p.u1)

theorem lost_rate :
    0 ≤ f.d*ratio f*(1-f.R*mass f e)+1-e*f.d/f.F ∧
    f.d*ratio f*(1-f.R*mass f e)+1-e*f.d/f.F ≤
      z.al*(1-z.R*z.a₀*(1-e))+1-e*z.d/z.F := by
  have n : 0 ≤ 1-f.R*mass f e :=
    sub_nonneg.mpr ((mul_le_of_le_one_left p.mass0.le p.Rmax).trans p.h1)
  have a : z.R*z.a₀*(1-e) ≤ f.R*mass f e := by
    rw [mul_assoc]
    exact mul_le_mul p.Rlo p.massL (mul_pos p.a0 p.ulo).le p.R0.le
  have u := mul_le_mul ((mul_le_of_le_one_left p.a0R.le p.du).trans p.alH)
    (sub_le_sub_left a 1) n p.alpha.le
  have v := div_le_div₀ (mul_nonneg p.g.e0 p.dg.le)
    (mul_le_mul_of_nonneg_left p.d p.g.e0) p.g.F p.F
  have w : e*f.d/f.F ≤ 1 := (div_le_one p.g.F).mpr
    ((mul_le_of_le_one_right p.g.e0 p.du).trans (p.g.e1.le.trans p.g.base))
  exact ⟨by linarith only [w,mul_nonneg (mul_pos p.dg p.a0R).le n],
    sub_le_sub (add_le_add_left u _) v⟩

theorem row_lower : z.row e ≤ chargePart f e := by
  have l := pow_le_pow_left₀ p.a0R.le p.alH 2
  have k := mul_le_mul p.bhi p.Rhi p.R0.le p.bb.le
  have w := mul_le_mul (mul_le_mul p.yhi l (sq_nonneg _) p.y0)
    (add_le_add_right (mul_le_mul_of_nonneg_right k p.ulo.le) _)
    (add_nonneg p.g.e0 (mul_pos (mul_pos p.g.b0 p.R0) p.ulo).le)
    (mul_nonneg p.y0 (sq_nonneg _))
  have s := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
      ((mul_le_of_le_one_left (sq_nonneg _) p.du).trans l) p.Rhi p.R0.le (sq_nonneg _))
    p.thH p.g.theta.le (mul_nonneg (sq_nonneg _) p.Up.le)) p.ulo.le
  have g : excessB f/f.x ≤ z.X*z.Z := (div_le_iff₀' p.g.x0).mpr p.epsZ
  have y := mul_le_mul g p.lost_rate.2 p.lost_rate.1 (mul_pos p.Xp p.drift).le
  have a := div_le_div₀ (mul_nonneg p.a0R.le p.g.e0)
    (mul_le_mul_of_nonneg_right p.alL p.g.e0) p.g.F p.F
  have n := mul_le_mul p.thL p.q (one_pos.le.trans (p.q0 p.g.e0)) p.g.theta.le
  unfold Axis.row chargePart
  linarith only [w,s,y,a,n]

end Window

#print axioms Window.lost_rate
#print axioms Window.row_lower
end Erdos1020.Slice.LinkPrice
