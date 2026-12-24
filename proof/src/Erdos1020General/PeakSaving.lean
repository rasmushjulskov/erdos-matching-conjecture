import Erdos1020General.PeakDrift
import Erdos1020General.RankLoss

/-! Retain the deletion loss in the joint variance bound for the large region. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

theorem left_price (f : Frame m r M T) (o : OnLine (m+1) r G H) (h : excess r G H < 1) :
    saved m r H ≤ excess r G H := by
  have hr := f.hr
  have a : 0 ≤ cov r (gapField r G H) (gapField r G H) := by
    rw [← centered_square f.within.le]
    unfold avg
    positivity
  rw [V_square (by omega) f.within.le o.toPair] at a
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  rw [saved]
  exact (defect_lower f.hm hr f.ground o).trans
    ((sub_nonneg.mp a).trans_eq (mul_comm _ _))

theorem total_loss (q : Scene m r M T G H) :
    energy m r G H + higherLoss m r G H ≤
      (upWeight (m+1) r/lowWeight (m+1) r+xParam m^4-saved m r H)*(1-excess r G H) := by
  have hm := q.hm
  have hr := q.f.hr
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have e := excess_range q.f q.o.toPair
  have a := saved_nn q.f q.o.toPair
  have s := Low.ordered_weight q.f.hm hr
  have u := pow_le_pow_left₀ (sub_nonneg.mpr s)
    (Weights.delta_cap (by omega : 4 ≤ m) (by omega : 2 ≤ r)) 2
  have t := (mul_le_of_le_one_right (sq_nonneg _) e.2).trans u
  have w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b.le s 2) a
  apply le_of_mul_le_mul_left _ (pow_pos b 2)
  refine (variance_bound q.f q.o).trans ?_
  dsimp only [Ordered.Sections.ceiling,densityH]
  rw [← q.o.densities.2,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr e.2)
  have z : lowWeight (m+1) r ^ 2 *
        (upWeight (m+1) r / lowWeight (m+1) r + xParam m ^ 4 - saved m r H) =
      lowWeight (m+1) r*(1-lowWeight (m+1) r)+(lowWeight (m+1) r*(1/(m:ℝ))^2)^2 -
        lowWeight (m+1) r^2*saved m r H := by
    unfold upWeight xParam
    field_simp
  rw [z]
  exact sub_le_sub (add_le_add_right t _) w

#print axioms left_price
#print axioms total_loss
end Erdos1020.Slice.Traces.Peak
