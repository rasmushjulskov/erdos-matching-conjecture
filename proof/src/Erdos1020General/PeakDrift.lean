import Erdos1020General.PeakRatio

/-! A two-sided bound for the drift in the corrected label and a bound for the residual. -/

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

theorem boost : premium m r ≤ xParam m^2*z.Z := by
  have t := p.band.b.trans (Low.ordered_weight p.band.hm' p.band.hr)
  have w : 0 ≤ 1+lowWeight m r*(1/(r:ℝ))/Low.remR r :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg (p.band.b0.trans_le t).le (by positivity)) p.band.R0.le)
  rw [p.scale_eq]
  have h := mul_le_mul p.loose_high p.ratio_right
    (le_trans (div_nonneg (sq_nonneg _) (by norm_num)) p.ratio_left) (w.trans p.loose_high)
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left p.cut.zh (sq_nonneg _))
  exact le_of_eq (by ring)

theorem xp : premium m r ≤ xParam m^2 :=
  p.boost.trans (mul_le_of_le_one_right (sq_nonneg _) p.cut.zu.le)
theorem cap : premium m r ≤ (1/96:ℝ)^2 :=
  p.xp.trans (pow_le_pow_left₀ p.band.x.le p.band.xmax _)
theorem Zp : 0 < z.Z := p.cut.z0.trans_le p.cut.zz

theorem drift (f : Frame m r M T) : zeta n m r ≤ xParam m*z.Z := by
  rw [zeta,rate_eq f.hm f.hr f.ground,div_le_iff₀ (div_pos p.band.x p.band.d0),
    ← mul_div_assoc,le_div_iff₀ p.band.d0]
  have h := (mul_le_of_le_one_right (premium_nn f.hm f.hr) p.band.d1).trans p.boost
  linarith only [h]

theorem drift_low (f : Frame m r M T) : xParam m*z.Z₀ ≤ zeta n m r := by
  rw [zeta,rate_eq f.hm f.hr f.ground,le_div_iff₀ (div_pos p.band.x p.band.d0),
    ← mul_div_assoc,div_le_iff₀ p.band.d0,p.scale_eq]
  have w := add_nonneg zero_le_one
    (div_nonneg (mul_nonneg p.band.b0.le p.Y0) p.band.U0.le)
  have h := mul_le_mul p.loose_low p.ratio_left (div_nonneg (sq_nonneg _) (by norm_num))
    (w.trans p.loose_low)
  have b := mul_le_mul h p.band.d (by exact p.band.s.dp.le)
    ((mul_nonneg w (div_nonneg (sq_nonneg _) (by norm_num))).trans h)
  apply le_trans _ b
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left p.cut.zl p.band.x.le) p.band.x.le)
  exact le_of_eq (by ring)

theorem d3 : z.d₃ ≤ gap3 m r := by
  apply p.cut.d3t.trans
  apply sub_le_sub_left
  exact mul_le_mul (mul_le_mul_of_nonneg_left p.band.xmax (by norm_num))
    p.ymax (by positivity) (by norm_num)

theorem price (f : Frame m r M T) : weight m r*(1+rate n r) ≤ z.dc := by
  have h : 0 ≤ 1-2*(1/(r:ℝ)) := by linarith only [p.ymax,p.y1]
  have v : 1-2*(1/(r:ℝ)) ≤ 1-2*z.Y := by linarith only [p.ymin]
  have w := mul_le_mul (pow_le_pow_left₀ p.band.R0.le p.band.upper 2) v h (sq_nonneg _)
  have yy := mul_nonneg (sq_nonneg g.U) (h.trans v)
  have d := mul_pos (pow_pos p.band.s.tp 2) p.cut.d3
  have k := mul_le_mul (pow_le_pow_left₀ p.band.s.tp.le p.band.t 2) p.d3
    p.cut.d3.le (sq_nonneg _)
  have u := fraction ((mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) h) p.band.d1).trans w)
    yy d k
  apply le_trans _ p.cut.dc
  exact mul_le_mul u (add_le_add_right (p.rho f) _)
    (add_nonneg zero_le_one (rate_pos (by have := f.hr; omega) f.within).le) (div_nonneg yy d.le)

end SetUp

end Test

#print axioms Test.SetUp.cap
#print axioms Test.SetUp.drift
#print axioms Test.SetUp.drift_low
#print axioms Test.SetUp.price
end Erdos1020.Slice.Traces.Peak
