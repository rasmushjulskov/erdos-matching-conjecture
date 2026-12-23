import Erdos1020General.PeakLimits
import Erdos1020General.WeightGap

/-! Normalize the adjacent weight ratio and enclose it uniformly over the band. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ}

namespace SetUp
variable (p : SetUp i m r g z)
include p

theorem scale_eq : premium m r =
    (1+lowWeight m r*(1/(r:ℝ))/Low.remR r) *
    (Slice.failure m r/Slice.failure (m+1) r-1) := by
  have hm := p.band.hm'
  have hr := p.band.hr
  have b := p.band.b0.trans_le p.band.b
  have t := Weights.gap_identity hm (by omega : 2 ≤ r)
  have w : lowWeight m r*(1/(r:ℝ))/Low.remR r = lowWeight m r/((r:ℝ)-1) := by
    rw [Low.remR,Ordered.Sections.R_eq hr]
    have a : (0:ℝ) < r := by positivity
    have d : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
    have e : 1-1/(r:ℝ) = ((r:ℝ)-1)/r := by field_simp
    rw [e]
    field_simp
  rw [w,premium,sub_eq_iff_eq_add,div_eq_iff b.ne']
  linarith only [t]

theorem ratio_left : xParam m^2/(2*(1+1/96)) ≤ Slice.failure m r/Slice.failure (m+1) r-1 := by
  have hm := p.band.hm'
  have hr := p.band.hr
  apply le_trans _ (Weights.ratio_low hm (by omega : 2 ≤ r))
  have a : (0:ℝ) < m := by positivity
  calc xParam m^2/(2*(1+1/96)) ≤ xParam m^2/(2*(1+xParam m)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by have := p.band.x; positivity)
          (by linarith only [p.band.xmax])
       _ = 1/(2*(m:ℝ)*(m+1)) := by rw [xParam]; field_simp

theorem ratio_right : Slice.failure m r/Slice.failure (m+1) r-1 ≤
    xParam m^2/(2*(1-1/96)-(1/96)^2) := by
  have hm := p.band.hm'
  have hr := p.band.hr
  apply le_trans (Weights.ratio_high hm (by omega : 2 ≤ r))
  have a : (0:ℝ) < m := by positivity
  have h : 0 < 2*(m:ℝ)*(m-1)-1 := by
    have k : (2:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have t : 2*(1-1/96)-(1/96:ℝ)^2 ≤ 2*(1-xParam m)-xParam m^2 := by
    linarith only [p.band.xmax,pow_le_pow_left₀ p.band.x.le p.band.xmax 2]
  have b : 0 < 2*(1-xParam m)-xParam m^2 := lt_of_lt_of_le (by norm_num) t
  apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) t)
  rw [xParam] at b ⊢
  field_simp
  linarith only

theorem loose_low : 1+g.b*z.Y/g.U ≤ 1+lowWeight m r*(1/(r:ℝ))/Low.remR r := by
  have h := p.band.b.trans (Low.ordered_weight p.band.hm' p.band.hr)
  exact add_le_add_right (fraction (mul_le_mul h p.ymin p.Y0 (p.band.b0.trans_le h).le)
    (mul_nonneg (p.band.b0.trans_le h).le (by positivity)) p.band.R0 p.band.upper) _

theorem loose_high : 1+lowWeight m r*(1/(r:ℝ))/Low.remR r ≤ 1+g.B*z.y/g.R :=
  add_le_add_right (fraction (mul_le_mul p.band.B p.ymax (by positivity) p.B0.le)
    (mul_nonneg p.B0.le p.yp.le) p.band.e.rp p.band.lower) _

end SetUp

end Test

#print axioms Test.SetUp.scale_eq
#print axioms Test.SetUp.ratio_left
#print axioms Test.SetUp.ratio_right
#print axioms Test.SetUp.loose_high
end Erdos1020.Slice.Traces.Peak
