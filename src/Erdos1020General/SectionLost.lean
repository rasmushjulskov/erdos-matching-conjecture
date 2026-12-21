import Erdos1020General.SectionMissing

/-! Compute the terms left by the two squares. The linear variance
contribution in the first identity will cancel the one in the boundary test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n} (f : Frame k r M T)
include f

theorem lost_eq (G : Family n) (H : Row n → ℝ) :
    let V := gapField r G H
    let W := nested (r-1) H
    let U := slack k r G H
    let B := lowWeight k r
    (-mean r (lost k r G H)) =
      lowWeight (k+1) r * energy k r G H + ip r W U + (1+B)*ip r V U -
      (1+B*excess r G H) * avgSlack k r G H - B * ip r V (tail k r G H) := by
  let V := gapField r G H
  let W := nested (r-1) H
  let U := slack k r G H
  let L := linear k r G H
  let B := lowWeight k r
  let u := avgSlack k r G H
  have e : mean r (lost k r G H) =
      mean r L + mean r U - ip r (upperTest k r G H) L -
        ip r W U - (1+B)*ip r V U + (B*mean r V)*u + B*ip r V (tail k r G H) := by
    unfold ip dot mean
    rw [← avg_add,← avg_sub,← avg_sub,← avg_mul_left,← avg_sub,← avg_mul_left,
      ← avg_mul_right,← avg_add,← avg_mul_left,← avg_add]
    refine avg_congr fun X _ => ?_
    dsimp only [V,W,U,L,u,B,lost,tail,upperTest,blend,upWeight,gapField]
    ring
  dsimp only [V,W,U,L,u,B] at e
  dsimp only
  rw [e,L_mean f,f.mean_U,LT f,gap_mean f.within.le]
  ring

theorem distance_eq (G : Family n) (H : Row n → ℝ) :
    mean r (distance k r G H) =
      ip r (slack k r G H) (slack k r G H) - energy k r G H := by
  have e : mean r (distance k r G H) =
      ip r (linear k r G H) (linear k r G H) -
      2*ip r (slack k r G H) (linear k r G H) + ip r (slack k r G H) (slack k r G H) := by
    unfold ip dot mean
    rw [← avg_mul_left,← avg_sub,← avg_add]
    exact avg_congr fun X _ => by unfold distance; ring
  rw [e,L_sq f,LU f]
  ring

def higherLoss (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  cov r (upperTest k r G H) (upperTest k r G H) / (lowWeight (k+1) r)^2 -
    energy k r G H

theorem cost_scale (G : Family n) (H : Row n → ℝ) :
    let T := upperTest k r G H
    (lowWeight (k+1) r)^2 * higherLoss k r G H = cov r T T - linearGram r T T := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  dsimp only
  rw [higherLoss,mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ b.ne'),scaled_energy hk (by omega) f.within]

theorem cost_pos (G : Family n) (H : Row n → ℝ) : 0 ≤ higherLoss k r G H := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  exact nonneg_of_mul_nonneg_right ((cost_scale f G H).symm ▸
    sub_nonneg.mpr (linear_size (by omega) f.within _).2) (pow_pos b 2)

#print axioms lost_eq
#print axioms distance_eq
#print axioms cost_scale
#print axioms cost_pos
end Erdos1020.Slice.Ordered.Sections
