import Erdos1020General.PeakFloor

/-! Cancel the common energy in the missing-row square, preserving the coefficient of the mean slack. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

private theorem balance {v b B p f m u e d q c D r t y z E x : ℝ}
    (b0 : 0 ≤ B) (a0 : 0 ≤ 1-B) (p0 : 0 ≤ p) (e0 : 0 ≤ E) (x0 : 0 ≤ x)
    (d0 : 0 ≤ d) (d1 : d ≤ x*(1+d)) (q1 : 1 ≤ q) (y0 : 0 ≤ y)
    (h : b ≤ 1+B*e-f) (s : u ≤ 0) (vr : r ≤ t) (j : -z ≤ y)
    (lo : b*(v-c*D)+f*u ≤ m+(1-B)*p)
    (hi : (1+d)*q*(m+(1+B)*p-b*q*(1-e)-(1+B*e)*u-B*r)+d*(1-B)*z ≤
      (1+d)/4*E) :
    b*(v-c*D-q*(1-e)-u) ≤ B*t + x*(1-B)*y + E/4 := by
  have g : b*(v-c*D-q*(1-e)-u)-B*t ≤
      m+(1+B)*p-b*q*(1-e)-(1+B*e)*u-B*r := by
    linarith only [lo,mul_nonneg b0 p0,mul_le_mul_of_nonpos_right h s,
      mul_le_mul_of_nonneg_left vr b0]
  have k := mul_le_mul_of_nonneg_left g
    (mul_nonneg (add_nonneg zero_le_one d0) (zero_le_one.trans q1))
  have a := mul_le_mul_of_nonneg_left j (mul_nonneg d0 a0)
  have f₁ := mul_le_mul_of_nonneg_right d1 (mul_nonneg a0 y0)
  have q₀ : 0 < (1+d)*q := mul_pos (by positivity) (zero_lt_one.trans_le q1)
  have g' := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
    (add_nonneg (mul_nonneg (mul_nonneg x0 a0) y0)
      (div_nonneg e0 (by norm_num : (0:ℝ) ≤ 4))) q1) (add_nonneg zero_le_one d0)
  apply le_of_mul_le_mul_left _ q₀
  linarith only [hi,k,a,f₁,g']

theorem rate_cut (p : Frame m r M T) : rate n r ≤ xParam m*(1+rate n r) := by
  have h := rate_pos (by have := p.hr; omega) p.within
  rw [← div_le_iff₀ (by positivity : 0 < 1+rate n r),rho_ratio p.hm p.hr p.ground]
  exact div_le_self (x_pos p.hm).le (Low.factor_one m r)

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ}

namespace Block
variable (d : Block i m r g z b M T G H)
include d


theorem combined :
    lowWeight (m+1) r*(energy m r G H - lo r (n-r)*higherLoss m r G H -
      offset n m r (excess r G H)*(1-excess r G H) - avgSlack m r G H) ≤
    lowWeight m r*(xParam m*risk m r G H) +
      xParam m*upWeight m r*
        ((upWeight m r/lowWeight (m+1) r)^2/(2*varianceRoot) * Real.sqrt (spread m r G H)) +
      (xParam m^2*higherLoss m r G H+avgSlack m r G H^2)/4 := by
  have f := d.q.f
  have o := d.q.o
  have hr := f.hr
  have r₀ := rate_pos (by omega) f.within
  have e := add_nonneg (mul_nonneg (sq_nonneg (xParam m)) d.D)
    (sq_nonneg (avgSlack m r G H))
  have p := mul_nonneg (div_nonneg (sq_nonneg (upWeight m r/lowWeight (m+1) r))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) root_pos.le)) (Real.sqrt_nonneg (spread m r G H))
  exact balance (low_pos f.hm (by omega : 2 ≤ r)).le (up_nonneg f.hm (by omega))
    (pay_nonneg f d.q.ls o.toPair) e d.p.band.x.le r₀.le (rate_cut f) (coeff_offset f o)
    p (mean_offset f o) (u_neg f o) (cross_bound f o) d.prod_cross
    (lower_total f G H) (square f d.q.ls o)

end Block

end Test

#print axioms Test.Block.combined
end Erdos1020.Slice.Traces.Peak
