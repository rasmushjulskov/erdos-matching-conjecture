import Erdos1020General.PeakDiscriminant
import Erdos1020General.RankBudget

/-! Lower bound the linear correlation by keeping the spectral midpoint and the exact slack mean. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

theorem response_eq (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    response m r G H = lowWeight (m+1) r * energy m r G H +
      lowWeight m r * ip r (gapField r G H) (linear m r G H) := by
  have e : ind G = fun X => upperTest m r G H X + lowWeight m r*gapField r G H X := by
    funext X
    unfold gapField upperTest blend upWeight
    ring
  rw [← LT p G H,response,e,ip,add,scale]
  rfl

theorem excess_range (p : Frame m r M T) (o : Pair (m+1) r G H) :
    0 ≤ excess r G H ∧ excess r G H ≤ 1 := by
  have hr := p.hr
  rw [← gap_mean p.within.le]
  exact (o.gap_prob (by omega)).mean_range

theorem saved_nn (p : Frame m r M T) (o : Pair (m+1) r G H) : 0 ≤ saved m r H := by
  have hr := p.hr
  have hm := p.hm
  have a : mean (r-1) H ≤ 1 := (avg_range fun X _ => o.range X).2
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Ordered.Sections.factor_pos m r).le)
    (up_nonneg (by omega) (by omega))) (sub_nonneg.mpr a)

theorem premium_nn (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 ≤ premium m r :=
  sub_nonneg.mpr ((one_le_div (low_pos (by omega) (by omega))).mpr (Low.ordered_weight hm hr))

theorem zeta_nn (p : Frame m r M T) : 0 ≤ zeta n m r :=
  div_nonneg (premium_nn p.hm p.hr) (rate_pos (by have := p.hr; omega) p.within).le

private theorem combine {x c b B u e j P F r₀ z E : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (hx : 0 ≤ x) (hi : x ≤ 1) (hc : 0 ≤ c) (hu : 0 ≤ u) (he : 0 ≤ e)
    (hj : 0 ≤ j) (hp : 0 ≤ P) (hr : 0 ≤ r₀) (hz : 0 ≤ z) (hE : 0 ≤ E)
    (eq : B-b = b*E)
    (h : b*(1+c*(1-x)/2)*F +
      c*(1-x)/2*(B*u*j-(B-b)*e*u-b*(P-e*(-z*u))) ≤ c*(1+x)/2*b*r₀) :
    F ≤ P+c/2*((1+x)*r₀+(E+z)*e*u) := by
  rw [eq] at h
  have g : 0 ≤ c*(1-x)/2 := by have := sub_nonneg.mpr hi; positivity
  apply le_of_mul_le_mul_left _ (show 0 < b*(1+c*(1-x)/2) by positivity)
  have f : 0 ≤ b*(E+z)*e*u := by positivity
  have a : 0 ≤ b*(c/2*((1+x)*r₀+(E+z)*e*u)) := by positivity
  linarith only [h, mul_nonneg g (mul_nonneg (mul_nonneg hB hu) hj),
    mul_nonneg hb.le hp,mul_nonneg (by positivity : 0 ≤ c*x/2) f,mul_nonneg g a]

def adjustment (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  let e := excess r G H
  zeta n m r * e*(1-e) - lo r (n-r)/2 *
    ((1+xParam m)*risk m r G H + (premium m r + zeta n m r)*e*(1-e))

theorem response_bound (p : Frame m r M T) (hm : 3 ≤ m) (o : OnLine (m+1) r G H)
    (ls : LSStatement m r) :
    lowWeight (m+1) r * energy m r G H + lowWeight m r * adjustment m r G H ≤
      response m r G H := by
  have hr := p.hr
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have B := low_pos p.hm (by omega : 2 ≤ r)
  have e := excess_range p o.toPair
  have d : lowWeight m r-lowWeight (m+1) r = lowWeight (m+1) r*premium m r := by
    rw [premium,mul_sub,mul_div_cancel₀ _ b.ne',mul_one]
  have v := middle_bound p hm o
  dsimp only [c₁,c₂] at v
  rw [reward_eq p o] at v
  have f := combine b B.le (x_pos p.hm).le ((x_half p.hm).trans (by norm_num))
    (lo_nonneg ..) (sub_nonneg.mpr e.2) e.1 (saved_nn p o.toPair)
    (o.gap_slack p.hm (by omega) p.ground ls) (Real.sqrt_nonneg _) (zeta_nn p)
    (premium_nn p.hm p.hr) d v
  rw [response_eq p]
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ B.le)
  rw [ip_tail p.within.le,reward_eq p o]
  dsimp only [adjustment,risk]
  linarith only [f]

#print axioms response_eq
#print axioms saved_nn
#print axioms response_bound
end Erdos1020.Slice.Traces.Peak
