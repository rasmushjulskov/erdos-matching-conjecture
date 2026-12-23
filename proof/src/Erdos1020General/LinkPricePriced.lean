import Erdos1020General.LinkPriceMeanCost
import Erdos1020General.LinkPriceCase
import Erdos1020General.LinkPricePayment
import Erdos1020General.LinkPriceThreshold

/-! The through-label costs in the residual range of the ordinary test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Pencil.Calc
attribute [local instance] reals
variable {M T : Row n} {z : Axis ℝ} {b : Fees ℝ} {c : LineData ℝ} {P : ℝ}
open Traces.Peak
variable {u : Tariff ℝ} {d : Burden ℝ} {o : Offer m r}

structure Priced (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ)
    (a : Fin n) (z : Axis ℝ) (b : Fees ℝ) (c : LineData ℝ) (P : ℝ)
    (u : Tariff ℝ) (d : Burden ℝ) : Prop extends Situation m r M T G H a z b c P where
  t : GoodTariff z b u
  w : GoodBurden z c u d
  endpt : excess r G H ≤ 27/100

theorem GoodBurden.extra_pos (w : GoodBurden z c u d) (p₀ : 0 ≤ P) (p₁ : P ≤ 1) :
    0 ≤ d.extra P :=
  add_nonneg (mul_nonneg w.eo (sub_nonneg.mpr p₁)) (mul_nonneg w.ei p₀)

theorem GoodBurden.compare (w : GoodBurden z c u d) (p₀ : 0 ≤ P) (p₁ : P ≤ 1) :
    z.K*(z.chi P-u.V) ≤ z.d*d.extra P := by
  have eq : z.chi P = (1-P)*z.chi 0+P*z.chi 1 := by
    unfold Axis.chi Axis.bound Axis.qBound
    ring
  have h := mul_le_mul_of_nonneg_left w.left (sub_nonneg.mpr p₁)
  have g := mul_le_mul_of_nonneg_left w.right p₀
  rw [eq,Burden.extra,blend]
  linarith only [h,g]

namespace Priced
variable (p : Priced m r M T G H a z b c P u d)
include p

theorem kpos : 0 < gain m r := p.place.R0.trans_le (gain_ge p.frame.hm p.frame.hr)
theorem Kpos : 0 < z.K := p.kpos.trans_le p.place.gain_upper
theorem lost_low : 0 ≤ lost m r a G H := lost_nonneg p.frame p.line.toPair p.final

theorem lost_high : lost m r a G H ≤ z.bound P := by
  have h := lost_le p.frame p.line p.final
  rw [p.last] at h
  exact h.trans (p.t.last_bound p.box p.p0 p.p1 p.endpt)

theorem chi_high : chi m r a G H ≤ z.chi P := by
  have h := chi_le p.frame p.line p.final
  rw [p.last] at h
  exact h.trans (p.box.chi_bound p.p0 p.p1 p.endpt p.lost_low p.lost_high)

theorem reserve_bound :
    gain m r*reserve m r a G H u.V ≤ gap m r*d.extra P := by
  have d₀ := p.w.extra_pos p.p0 p.p1
  apply (mul_le_mul_of_nonneg_right p.place.gain_upper
    (show 0 ≤ reserve m r a G H u.V from le_max_left ..)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right p.place.d d₀)
  rw [reserve,mul_max_of_nonneg _ _ p.Kpos.le,mul_zero]
  exact max_le (mul_nonneg p.box.d0.le d₀)
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right p.chi_high u.V) p.Kpos.le).trans
      (p.w.compare p.p0 p.p1))

theorem displacement (l : Matches z u P o) :
    max 0 (-(Peak.center m r a G H+o.q)) ≤ z.al*(excess r G H-z.el) := by
  have h := lost_le p.frame p.line p.final
  rw [p.last] at h
  have g := (add_le_add_left h ((actual n m r).zeta*(1-excess r G H))).trans
    ((p.t.last_shift p.box p.p0 p.p1).trans (p.t.shift_bound p.box p.p0 p.p1))
  have a₀ := p.line.slack_mean p.frame.within.le
  change avgSlack m r G H = meanU n m r (excess r G H) at a₀
  rw [Peak.center,l.q,a₀,slack_eq]
  unfold lost at g
  exact max_le (mul_nonneg p.box.alpha.le (sub_nonneg.mpr p.box.l)) (by linarith only [g])

theorem level_eq :
    offLevel m r a G H = (actual n m r).mu (excess r G H)/(actual n m r).b +
      rate n r*lost m r a G H := by
  rw [offLevel,off_average p.frame,scaled_mean p.frame p.line,lost,mul_neg,sub_eq_add_neg]

theorem off_lower : (lowWeight (m+1) r)⁻¹ ≤ 8/5*offLevel m r a G H := by
  have y := div_le_div_of_nonneg_right p.box.mean_low p.box.g.b0.le
  have j := mul_nonneg (by unfold rate; positivity : 0 ≤ rate n r) p.lost_low
  rw [p.level_eq]
  change ((actual n m r).b)⁻¹ ≤ _
  rw [div_eq_mul_inv] at y
  linarith only [y,j]

theorem off_power : offLevel m r a G H^4 ≤ 28/5*d.Ds^2 := by
  have h := mul_le_mul p.box.rhoH (p.lost_high.trans (p.box.bound0 p.p0))
    p.lost_low p.box.rho.le
  have u := sub_le_self (ratio (actual n m r)) (mul_nonneg p.box.epos p.box.g.e0)
  have v := add_le_add (u.trans p.box.alH) h
  rw [← Window.level] at v
  have j₀ : offLevel m r a G H ≤ z.al+z.ρ*z.bound 0 := p.level_eq.trans_le v
  have j := nonneg_of_mul_nonneg_right
    ((inv_nonneg.mpr (show 0 ≤ lowWeight (m+1) r from p.place.bpos.le)).trans p.off_lower) (by norm_num : (0:ℝ) < 8/5)
  exact (pow_le_pow_left₀ j j₀ 4).trans ((pow_mul _ 2 2).trans_le p.w.var)

end Priced

#print axioms GoodBurden.compare
#print axioms Priced.reserve_bound
#print axioms Priced.displacement
#print axioms Priced.off_lower
#print axioms Priced.off_power
end Erdos1020.Slice.LinkPrice
