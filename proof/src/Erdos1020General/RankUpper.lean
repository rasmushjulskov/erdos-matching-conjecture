import Erdos1020General.RankDiscount

/-! After the spectral square the positive upper-layer payment remains available to pay for the moving cut. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def paidGap (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  upWeight m r * ip r (gapField r G H) (slack m r G H)

def squarePrice (x c b D₀ : ℝ) := c*(1/(16*b)+x/(1-x)*b*D₀)

variable {c h v a k s u : ℝ} {P Q : ℝ → ℝ}

theorem upper (f : Frame m r M T) (hm : 3 ≤ m) (p : Pair (m+1) r G H) (ls : LSStatement m r)
    (cap : Cap m r G H c h) (g : Curve.Quote c h (inclusion m r) v a k s u P Q) :
    let b := lowWeight (m+1) r
    revenue m r G H P Q+a*paidGap m r G H ≤
      a*(b*energy m r G H + squarePrice (xParam m) (lo r (n-r)) b (higherLoss m r G H)) +
      avgSlack m r G H*(a*upWeight m r*excess r G H+held m r G H P Q) + fee m r G H k := by
  have t := revenue_upper f p ls cap g
  rw [discount_mean p cap g f] at t
  have h := mul_le_mul_of_nonneg_left (refund_bound f hm G H (rebate_range p cap g)) g.pos
  dsimp only [refund] at h
  have e : mean r (upperTest m r G H) = mean (r-1) H+upWeight m r*excess r G H := by
    rw [test_mean f.within.le,excess,Score,upWeight]
    ring
  rw [e] at h
  dsimp only [squarePrice,paidGap]
  linarith only [t,h]

theorem held_linear (f : Frame m r M T) (p : Pair (m+1) r G H)
    (cap : Cap m r G H c h) (g : Curve.Quote c h (inclusion m r) v a k s u P Q) :
    a*mean (r-1) H-k/inclusion m r*ip r (nested (r-1) H) (slack m r G H) ≤
      held m r G H P Q := by
  have hr := f.hr
  rw [adj_extend (by omega) f.within.le]
  unfold held ip dot mean
  rw [← avg_mul_left,← avg_mul_left,← avg_sub]
  apply avg_mono
  intro Y hy
  dsimp only
  rcases (p.range Y).1.eq_or_lt with z|z
  · simp [← z]
  have b := mul_le_mul_of_nonneg_left (g.keep _ (cap Y hy z).1).2.2 z.le
  apply le_trans _ b
  unfold w Z
  exact le_of_eq (by ring)

theorem held_bound (f : Frame m r M T) (hm : 3 ≤ m) (p : Pair (m+1) r G H) (ls : LSStatement m r)
    (cap : Cap m r G H c h) (g : Curve.Quote c h (inclusion m r) v a k s u P Q)
    (u0 : avgSlack m r G H ≤ 0) :
    a*mean (r-1) H-k/inclusion m r *
      (lowWeight (m+1) r*(energy m r G H+xParam m^2*higherLoss m r G H)) ≤
      held m r G H P Q := by
  have hr := f.hr
  apply le_trans _ (held_linear f p cap g)
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (div_nonneg g.cost (incl_pos f.hm hr).le)
  have e := total_limit f hm G H
  have h := (p.blend_prob (by omega) m f.hm).mean_range.1
  dsimp only at e
  have b := mul_nonpos_of_nonneg_of_nonpos h u0
  have t := mul_nonneg (up_nonneg f.hm (by omega : 2 ≤ r)) (pay_nonneg f ls p)
  linarith only [b,t,e]

#print axioms upper
#print axioms held_bound
end Erdos1020.Slice.Traces.Low
