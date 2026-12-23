import Erdos1020General.RankStar
import Erdos1020General.SectionPacket

/-! An upper bound on the sum of the first energy and the higher loss. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def total (m r : ℕ) (e : ℝ) :=
  (upWeight (m+1) r/lowWeight (m+1) r+xParam m^4)*(1-e)

theorem loss_max (q : Scene m r M T G H) :
    energy m r G H + higherLoss m r G H ≤ total m r (excess r G H) := by
  have hm := q.hm
  have hr := q.f.hr
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have e := (q.o.gap_prob (by omega)).mean_range
  rw [gap_mean q.f.within.le] at e
  have h := (avg_range (S := space (r-1) (Fin n)) fun i _ => q.o.range i).2
  change mean (r-1) H ≤ 1 at h
  rw [q.o.densities.2] at h
  have a : 0 ≤ saving m r (densityH m r (excess r G H)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Ordered.Sections.factor_pos _ _).le)
      (up_pos (by omega) (by omega)).le) (sub_nonneg.mpr h)
  have u := pow_le_pow_left₀ (sub_nonneg.mpr (ordered_weight q.f.hm hr))
    (Weights.delta_cap (by omega : 4 ≤ m) (by omega : 2 ≤ r)) 2
  have t := (mul_le_of_le_one_right (sq_nonneg _) e.2).trans u
  apply le_of_mul_le_mul_left _ (pow_pos b 2)
  refine (variance_bound q.f q.o).trans ?_
  rw [total,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr e.2)
  have z : lowWeight (m+1) r ^ 2 *
        (upWeight (m+1) r / lowWeight (m+1) r + xParam m ^ 4) =
      lowWeight (m+1) r*(1-lowWeight (m+1) r)+(lowWeight (m+1) r*(1/(m:ℝ))^2)^2 := by
    unfold upWeight xParam
    field_simp
    <;> ring
  rw [z]
  exact (sub_le_self _ (mul_nonneg (sq_nonneg _) a)).trans (add_le_add_right t _)

theorem slack_sq (q : Scene m r M T G H) : avgSlack m r G H ^ 2 ≤ xParam m ^ 2 := by
  have hm := q.hm
  have hr := q.f.hr
  have e := (q.o.gap_prob (by omega)).mean_range
  rw [gap_mean q.f.within.le] at e
  have x := x_pos q.f.hm
  have a := reward_bound q.f (by omega) q.o
  have z := reward_pos q.f.hm hr e.2
  have u : avgSlack m r G H ≤ 0 := a.2.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) z)
  have l : -xParam m ≤ avgSlack m r G H := by linarith only [a.1,mul_nonneg x.le e.1]
  nlinarith only [l,u,x]

#print axioms loss_max
#print axioms slack_sq
end Erdos1020.Slice.Traces.Low
