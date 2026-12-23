import Erdos1020General.LinkPriceFeeMix

/-! The three rational allowances imply (3) and its variance-strengthened
form for every point of the band. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}
variable {b : Fees ℝ}

namespace Window
variable (p : Window z f e) (v : CheckedFees z b)
include p v

theorem fee_norm : f.b*((1-f.B)/f.b)^4 ≤
    16*f.theta*(1+f.C/f.size e)*(f.q e)^2*(1-e)*b.p := by
  let L := (z.q z.el)^2*(1-z.el)
  let H := (z.q z.ef)^2*(1-z.ef)
  let c := 16*z.th₀*z.jac*b.p
  have a : z.b*(z.al^2)^2 ≤ c*min L H := by
    rcases le_total L H with l|l
    · rw [min_eq_left l]
      dsimp only [c,L]
      linarith only [v.left]
    rw [min_eq_right l]
    dsimp only [c,H]
    linarith only [v.right]
  have k := mul_pos p.al0 p.xgap
  have w : min L H ≤ (z.q e)^2*(1-e) :=
    cubic_min p.l p.h p.e0.le p.end1.le k.le (min_le_left _ _) (min_le_right _ _)
  have f₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((one_pos.trans_le (p.q0 p.g.e0)).le) p.q 2) p.ulo.le
  have v₁ := mul_le_mul p.bhi (pow_le_pow_left₀ (div_pos p.g.B1 p.g.b0).le p.alphaA 4)
    (by positivity) p.bb.le
  have d : 0 ≤ c := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.th0.le) v.jac.le) v.p0
  have u := mul_le_mul (mul_le_mul_of_nonneg_left p.thL (by norm_num : (0:ℝ) ≤ 16))
    p.jac v.jac.le (mul_nonneg (by norm_num) p.g.theta.le)
  have g := mul_le_mul_of_nonneg_right u
    (mul_nonneg (mul_nonneg (sq_nonneg (f.q e)) p.ulo.le) v.p0)
  rw [← pow_mul] at a
  refine v₁.trans (a.trans ((mul_le_mul_of_nonneg_left (w.trans f₁) d).trans ?_))
  dsimp only [c,Axis.jac]
  linarith only [g]

theorem budget : Budget f e b.G (b.top z e) b.H b.p b.w :=
  ⟨p.fee_roof v,v.H0,p.fee_cost v,v.p0,p.fee_norm v,p.fee_dist v,
    (add_le_add_left (add_le_add_left (p.fee_mix v) _) _).trans v.total⟩

end Window

#print axioms Window.fee_norm
#print axioms Window.budget
end Erdos1020.Slice.LinkPrice
