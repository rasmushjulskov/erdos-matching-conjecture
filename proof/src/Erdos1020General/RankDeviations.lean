import Erdos1020General.RankMoments

/-! Two costs for insertion. One test is centered, the other only needs the second moment on successful parents. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

structure Deviations (x d R₀ b A v D₀ p q : ℝ) : Prop where
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  first : R₀/d*(v*((A/b)^2-v)) ≤ p^2
  second : v*(v+x^2*D₀) ≤ q^2

abbrev Costs (m r : ℕ) (G : Family n) (H : Row n → ℝ) (p q : ℝ) :=
  Deviations (xParam m) (gap m r) (remR r) (lowWeight (m+1) r) (upWeight m r)
    (energy m r G H) (higherLoss m r G H) p q

def lastProduct (m r : ℕ) (G : Family n) (H W : Row n → ℝ) (Y : Row n) :=
  W Y*Z m r G H Y

variable {W : Row n → ℝ} {a b : ℝ} (f : Frame m r M T)
include f

theorem first_error (p : Pair (m+1) r G H) (ha : 0 ≤ 2*upWeight m r-1)
    (d : Costs m r G H a b) (h : Probability (r-1) W) :
    -(xParam m*a/2) ≤ ip (r-1) (projected m r G H) W := by
  have hn := f.within
  have z : ip (r-1) (projected m r G H) (projected m r G H) ≤ (xParam m*a)^2 := by
    have e : 0 ≤ remR r := by unfold remR Ordered.Sections.R; positivity
    have w := div_nonneg (mul_nonneg (sq_nonneg (xParam m)) e) (gap_positive f.hm f.hr).le
    apply (lower_projection f G H).trans
    apply (mul_le_mul_of_nonneg_left (product_cap f p ha) w).trans
    rw [mul_pow,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left d.first (sq_nonneg _)
  rw [div_eq_mul_one_div]
  exact Outer.ip_low (by omega) (kcenter f G H) (mul_nonneg (x_pos f.hm).le d.p0)
    (by norm_num) z (h.quarter.trans_eq (by norm_num))

theorem loss_Z (G : Family n) (H : Row n → ℝ) :
    cov (r-1) (Z m r G H) (Z m r G H) ≤
      energy m r G H+xParam m^2*higherLoss m r G H := by
  have hr := f.hr
  have d := distance_limit f G H
  rw [distance_eq f] at d
  unfold cov Z
  rw [projected_mean (by omega) f.within.le,f.mean_U]
  linarith only [d,projected_square (by omega) f.within.le (slack m r G H)]

theorem weight_square (u : avgSlack m r G H ≤ 0)
    (h : Probability (r-1) W) (ok : ∀ Y ∈ space (r-1) (Fin n), 0 < W Y → 0 ≤ Z m r G H Y) :
    let F := lastProduct m r G H W
    ip (r-1) F F ≤ energy m r G H+xParam m^2*higherLoss m r G H := by
  have hr := f.hr
  have hn := f.within
  apply le_trans _ (loss_Z f G H)
  rw [← centered_square (by omega : r-1 ≤ n)]
  have t : mean (r-1) (Z m r G H) = avgSlack m r G H :=
    (projected_mean (by omega) f.within.le _).trans (f.mean_U _ _)
  rw [t]
  apply avg_mono
  intro Y hy
  dsimp only [lastProduct]
  rcases (h Y hy).1.eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
    exact sq_nonneg _
  rw [← sq]
  have z := ok Y hy e
  apply pow_le_pow_left₀ (mul_nonneg e.le z) _ 2
  exact (mul_le_of_le_one_left z (h Y hy).2).trans (by linarith only [u])

theorem second_error (d : Costs m r G H a b) (u : avgSlack m r G H ≤ 0)
    (h : Probability (r-1) W) (ok : ∀ Y ∈ space (r-1) (Fin n), 0 < W Y → 0 ≤ Z m r G H Y) :
    ip (r-1) (linear m r G H) (lastProduct m r G H W) ≤ b := by
  let L := linear m r G H
  let J := lastProduct m r G H W
  have v : 0 ≤ energy m r G H := (nonneg _ _).trans (L_sq f G H).le
  apply le_of_sq_le_sq _ d.q0
  exact (Exterior.ip_cauchy _ L J).trans ((mul_le_mul (lower_linear f G H)
    (weight_square f u h ok) (nonneg _ _) v).trans d.second)

#print axioms first_error
#print axioms loss_Z
#print axioms second_error
end Erdos1020.Slice.Traces.Low
