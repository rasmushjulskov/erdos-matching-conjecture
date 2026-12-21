import Erdos1020General.AnchorD

/-! Linear and disjoint covariances of the two test functions with
the marked count and its two indicators. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r d : ℕ} {M T : Row n}

theorem D_add (r : ℕ) (f g : Row n → ℝ) (a b : ℝ) (X : Row n) :
    D r (fun Y => a*f Y+b*g Y) X = a*D r f X+b*D r g X := by
  simp only [D,mean,K,avg_add,avg_mul_left]
  ring

theorem D_test (hm : 2 ≤ m) (hr : 2 ≤ r) (G : Family n) (H : Row n → ℝ) (X : Row n) :
    D r (upperTest m r G H) X =
      lowWeight (m+1) r * (slack m r G H X-avgSlack m r G H) := by
  have b := low_pos (by omega : 2 ≤ m+1) hr
  rw [D,Fintype.card_fin,ratio_one,slack,avgSlack,rate,← sub_div,
    ← mul_div_assoc, mul_comm (lowWeight _ _), mul_div_mul_right _ _ b.ne']
  ring

theorem D_upper (hm : 2 ≤ m) (hr : 2 ≤ r) (hn : r ≤ n)
    (G : Family n) (H : Row n → ℝ) (X : Row n) :
    D r (ind G) X = (lowWeight (m+1) r*(slack m r G H X-avgSlack m r G H) -
      lowWeight m r * secondField r H X)/upWeight m r := by
  have t := D_test hm hr G H X
  unfold upperTest blend at t
  rw [D_add] at t
  rw [eq_div_iff (up_pos hm hr).ne',second_eq hn]
  linarith only [t]

theorem test_count (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    cov r (upperTest m r G H) (number M) =
      lowWeight (m+1) r * markScale n m r * markMean m r M G H := by
  have h := p.hr
  have a := p.hm
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  rw [number_cov (by omega) p.within,markScale,markMean]
  have e (i) : coeff r (upperTest m r G H) i = lowWeight (m+1) r * label m r G H i :=
    (mul_div_cancel₀ _ b.ne').symm
  simp_rw [e,← mul_sum,K5M2.sum_eq_card_mul_avg M (label m r G H),p.size]
  ring

def anchor (r : ℕ) (M : Row n) (H : Row n → ℝ) :=
  cov r (nested (r-1) H) (number M)

theorem Frame.upper_count (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    cov r (ind G) (number M) = (lowWeight (m+1) r * markScale n m r * markMean m r M G H -
      lowWeight m r * anchor r M H)/upWeight m r := by
  have h := p.hr
  rw [eq_div_iff (up_pos p.hm (by omega : 2 ≤ r)).ne',← test_count p,anchor]
  unfold cov upperTest blend ip dot mean
  simp only [add_mul,mul_assoc,avg_add,avg_mul_left]
  ring

theorem Frame.upper_field (p : Frame m r M T) (hd : d ≤ 1) (G : Family n) (H : Row n → ℝ) :
    ip r (D r (ind G)) (mask M d) =
      (lowWeight (m+1) r * (mean r (mask M d) *
        (block r d M (slack m r G H) T-avgSlack m r G H)) -
       lowWeight m r * (mean r (mask M d) * block r d M (secondField r H) T))/upWeight m r := by
  have h := p.hr
  have hr : 2 ≤ r := by omega
  rw [eq_div_iff (up_pos p.hm hr).ne',mul_sub (mean _ _),← p.mask_ip hd,← p.mask_ip hd]
  unfold ip dot mean
  simp only [← avg_mul_left,← avg_mul_right,← avg_sub]
  refine avg_congr fun X _ => ?_
  rw [D_upper p.hm hr p.within.le G H,mul_right_comm,div_mul_cancel₀ _ (up_pos p.hm hr).ne']
  ring

theorem Frame.lower_field (p : Frame m r M T) (hd : d ≤ 1) (H : Row n → ℝ) :
    ip r (D r (nested (r-1) H)) (mask M d) =
      mean r (mask M d) * block r d M (secondField r H) T := by
  rw [← second_eq p.within.le,← p.mask_ip hd]
  exact comm _ _ _

#print axioms D_test
#print axioms D_upper
#print axioms Frame.upper_count
#print axioms Frame.upper_field
#print axioms Frame.lower_field
end Erdos1020.Slice.Traces
