import Erdos1020General.SectionEnergy

/-! Retain the product with the disjoint gap field in the boundary
inequality. No upper estimate on this product is used here. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n} (f : Frame k r M T)
include f

theorem mixed_prod (G : Family n) (H : Row n → ℝ) :
    ip r (D r (nested (r-1) H)) (prod k r G H) = (-Slice.mixed k r G H H (label k r G H)) := by
  have e := f.mean_J H
  rw [← second_eq f.within.le,Slice.mixed]
  unfold ip dot prod linear
  simp_rw [mul_sub]
  rw [avg_sub,avg_mul_right,show avg (space r (Fin n)) (secondField r H) = 0 from e,
    zero_mul,sub_zero,div_eq_mul_inv,← avg_mul_right,← neg_one_mul,← avg_mul_left]
  refine avg_congr fun X _ => ?_
  ring

theorem prod_slack (G : Family n) (H : Row n → ℝ) :
    let U := slack k r G H
    let L := linear k r G H
    let v := energy k r G H
    lowWeight (k+1) r * ip r (prod k r G H) U =
      mean r (fun X => upperTest k r G H X * L X * U X) -
        (upWeight k r + lowWeight (k+1) r * avgSlack k r G H)*v := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have e : ip r (prod k r G H) (slack k r G H) =
      (mean r (fun X => upperTest k r G H X * linear k r G H X * slack k r G H X) -
        upWeight k r * ip r (slack k r G H) (linear k r G H)) / lowWeight (k+1) r -
      energy k r G H * mean r (slack k r G H) := by
    unfold ip dot mean
    rw [div_eq_mul_inv,← avg_mul_left,← avg_sub,← avg_mul_right,← avg_mul_left,← avg_sub]
    refine avg_congr fun X _ => ?_
    unfold prod
    ring
  dsimp only
  rw [e,LU f,f.mean_U,mul_sub,mul_div_cancel₀ _ b.ne']
  ring

theorem mixed_gain (G : Family n) (H : Row n → ℝ) :
    let U := slack k r G H
    let L := linear k r G H
    let v := energy k r G H
    (-Slice.mixed k r G H H (label k r G H)) =
      mean r (fun X => upperTest k r G H X * L X * U X) -
        (upWeight k r + lowWeight (k+1) r * avgSlack k r G H)*v -
      upWeight k r * ip r (D r (gapField r G H)) (prod k r G H) := by
  have hr := f.hr
  rw [← mixed_prod f,gap_ip f.hm (by omega),prod_mean f,mul_zero,sub_zero,prod_slack f]

theorem boundary_pay (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    let W := nested (r-1) H
    let U := slack k r G H
    let L := linear k r G H
    let v := energy k r G H
    let A := upWeight k r
    let B := lowWeight (k+1) r
    let h := mean (r-1) H
    let d := rate n r
    mean r (fun X => (1-W X+d*(1-upperTest k r G H X))*L X*U X) +
      d*A*ip r (D r (gapField r G H)) (prod k r G H) ≤
    (1+d-h-d*(A+B*avgSlack k r G H))*v := by
  have h := Pencil.small_boundary f p ls
  rw [Pencil.no_deletion,← linear] at h
  have e := congrArg (rate n r * ·) (mixed_gain f G H)
  have l := LU f G H
  dsimp only at e ⊢
  have a : ∀ (u w t z : Row n → ℝ) (d : ℝ),
      mean r (fun X => (1-w X+d*(1-t X))*z X*u X) =
        (1+d) * ip r u z - mean r (fun X => w X*z X*u X) -
        d * mean r (fun X => t X*z X*u X) := by
    intro u w t z d
    unfold mean ip dot
    rw [← avg_mul_left,← avg_sub,← avg_mul_left,← avg_sub]
    exact avg_congr fun X _ => by ring
  rw [a,l]
  linarith only [e,h]

#print axioms mixed_prod
#print axioms prod_slack
#print axioms boundary_pay
end Erdos1020.Slice.Ordered.Sections
