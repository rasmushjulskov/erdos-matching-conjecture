import Erdos1020General.LinkPriceFeeRoof

/-! The two rates in the mixed comparison. When the correction is
negative, replacing its denominator by two need not be sound. -/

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
include p

theorem second_gap : z.d₂ ≤ 1-2*f.x*f.y := by
  change 1-2*z.X*z.y ≤ _
  have g := p.fy
  have t := p.Xp
  gcongr
  · exact p.x
  exact p.yhi

theorem half_high :
    f.halfHigh/(f.x*(1+f.halfLow)) ≤ z.U*(1+z.X)/(2*z.d₂) := by
  have q := p.d2.trans_le p.second_gap
  have r : 0 < 1+f.halfLow := add_pos_of_pos_of_nonneg one_pos p.g.toBasic.low
  have s := p.g.x0
  have k : f.halfHigh = f.x*f.R/(1-2*f.x*f.y)*(1+f.x)/2 := by
    change f.c*(1+f.x)/2 = _
    rw [p.eqc]
  have w : f.halfHigh/(f.x*(1+f.halfLow)) =
      (f.R*(1+f.x)/(2*(1-2*f.x*f.y)))/(1+f.halfLow) := by
    rw [k]
    field_simp
  have n := mul_pos p.R0 (add_pos one_pos p.g.x0)
  rw [w]
  refine le_trans (div_le_self (div_nonneg n.le (by positivity))
    (le_add_of_nonneg_right p.g.toBasic.low)) ?_
  exact div_le_div₀ (mul_pos p.Up (add_pos one_pos p.Xp)).le
    (mul_le_mul p.Rhi (add_le_add_right p.x _) (add_pos one_pos s).le p.Up.le)
    (mul_pos (by norm_num) p.d2) (mul_le_mul_of_nonneg_left p.second_gap (by norm_num))

theorem half_low :
    f.halfLow/(f.x*(1+f.halfLow)) = mixedRate f.x f.y f.R := by
  have i : f.halfLow = f.x*f.R/(1-2*f.x*f.y)*(1-f.x)/2 := by
    change f.c*(1-f.x)/2 = _
    rw [p.eqc]
  rw [i]
  exact mixed_eq p.g.x0 (p.d2.trans_le p.second_gap) p.g.x1.le p.R0.le

include v

theorem signed_fee :
    f.halfLow/(f.x*(1+f.halfLow))*((f.zeta+excessB f)*e-f.pi e) ≤ b.S := by
  rw [p.half_low]
  obtain ⟨_,l,h⟩ := signed_rates p.g.x0.le p.x p.xp1.le p.fy p.ylo p.yhi
    p.Rp.le p.Rlo p.Rhi p.d2
  have w : z.R*(1-z.X)/(2+z.X*b.D) ≤ lowerRate z.X z.Y z.R z.U := by
    have d := p.Xp
    exact div_le_div_of_nonneg_left (mul_pos p.Rp p.xgap).le (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left (max_le v.D0 v.D1) d.le) _)
  have f₁ : 0 ≤ z.R*(1-z.X)/(2+z.X*b.D) :=
    div_nonneg (mul_pos p.Rp p.xgap).le (add_nonneg (by norm_num) (mul_nonneg p.Xp.le v.D0))
  have g := (sub_le_sub (mul_le_mul_of_nonneg_right
    (add_le_add p.zcap p.emax) p.g.e0) p.pi).trans (v.correction p.l p.h)
  exact (signed_allowance f₁ (w.trans l) h g).trans (max_le v.ns v.ps)

theorem fee_mix : mixedBudget f e b.H ≤ b.A := by
  have s := add_le_add (mul_le_mul_of_nonneg_right p.half_high v.H0) (p.signed_fee v)
  unfold mixedBudget
  apply le_trans (mul_le_mul_of_nonneg_left s p.g.B0.le)
  rcases le_total (z.U*(1+z.X)/(2*z.d₂)*b.H+b.S) 0 with l|l
  · exact (mul_nonpos_of_nonneg_of_nonpos p.g.B0.le l).trans v.a0
  exact (mul_le_mul_of_nonneg_right p.Bhi l).trans v.a1

end Window

#print axioms Window.half_high
#print axioms Window.signed_fee
#print axioms Window.fee_mix
end Erdos1020.Slice.LinkPrice
