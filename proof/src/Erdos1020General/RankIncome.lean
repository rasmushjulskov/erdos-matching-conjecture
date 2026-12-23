import Erdos1020General.RankSlope

/-! Estimate the income and the shortfall at a fixed moving threshold. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def diffCost (m r n : ℕ) (k a b : ℝ) :=
  xParam m*(inclusion m r*k)*diffScale m r*(a/2+rate n r*b)

def shortfall (m r : ℕ) (G : Family n) (H : Row n → ℝ) (u : ℝ) :=
  ip (r-1) H fun Y => max 0 (u-Z m r G H Y)

variable {c h a k s u x y : ℝ} {P Q : ℝ → ℝ}
    (f : Frame m r M T) (p : Pair (m+1) r G H) (cap : Cap m r G H c h)
    (g : Curve.Quote c h (inclusion m r) (energy m r G H) a k s u P Q)

include f p cap g

theorem income_lower :
    mean (r-1) H*s ≤ earned m r G H P Q+a*shortfall m r G H u := by
  unfold earned shortfall ip dot mean
  rw [← avg_mul_right,← avg_mul_left,← avg_add]
  apply avg_mono
  intro Y hy
  dsimp only
  rcases (p.range Y).1.eq_or_lt with z|z
  · simp [← z]
  have e := g.pay _ (cap Y hy z).1
  rw [w_id f.hm f.hr] at e
  apply (mul_le_mul_of_nonneg_left e z.le).trans
  exact le_of_eq (by ring)

set_option maxHeartbeats 600000 in
theorem income_upper (ha : 0 ≤ 2*upWeight m r-1) (u0 : avgSlack m r G H ≤ 0)
    (d : Costs m r G H x y) :
    earned m r G H P Q ≤ revenue m r G H P Q + diffCost m r n k x y := by
  let W := tilt m r G H Q k
  let t := inclusion m r*diffScale m r*k
  let J := projected m r G H
  let L := linear m r G H
  let B := lastProduct m r G H W
  have t0 : 0 ≤ t := mul_nonneg (mul_nonneg (incl_pos f.hm f.hr).le
    (zero_le_one.trans (diff_one f.hm f.hr))) g.cost
  have w0 : Probability (r-1) W := tilt_prob p g
  have e : earned m r G H P Q ≤ revenue m r G H P Q +
      t * (xParam m*rate n r*ip (r-1) L B - ip (r-1) J W) := by
    unfold earned revenue ip dot mean
    rw [← avg_mul_left,← avg_sub,← avg_mul_left,← avg_add]
    exact avg_mono fun Y hy => earned_piece p g f hy
  apply e.trans
  apply add_le_add (le_refl _)
  have a1 := first_error f p ha d w0
  have a2 : ip (r-1) L B ≤ y :=
    second_error f d u0 w0 (fun _ hy z => tilt_support p f cap hy z)
  have h := mul_nonneg (x_pos f.hm).le (rate_pos (by have := f.hr; omega) f.within).le
  apply (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left a2 h) a1) t0).trans
  exact le_of_eq (by unfold t diffCost; ring)

theorem income (hm : 3 ≤ m) (ls : LSStatement m r) (ha : 0 ≤ 2*upWeight m r-1)
    (u0 : avgSlack m r G H ≤ 0) (d : Costs m r G H x y) :
    let b := lowWeight (m+1) r
    mean (r-1) H*s + a*paidGap m r G H ≤
      a*(b*energy m r G H + squarePrice (xParam m) (lo r (n-r)) b (higherLoss m r G H)) +
      avgSlack m r G H*(a*upWeight m r*excess r G H+held m r G H P Q) +
      fee m r G H k + diffCost m r n k x y + a*shortfall m r G H u := by
  dsimp only
  linarith only [income_lower f p cap g,income_upper f p cap g ha u0 d,upper f hm p ls cap g]

#print axioms income_lower
#print axioms income_upper
#print axioms income
end Erdos1020.Slice.Traces.Low
