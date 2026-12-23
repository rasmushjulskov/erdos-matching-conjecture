import Erdos1020General.PeakProduct

/-! Lower bound the total payment with the lower endpoint of the spectral interval. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

theorem lower_total (f : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let U := slack m r G H
    let V := gapField r G H
    let W := nested (r-1) H
    lowWeight (m+1) r * (energy m r G H - lo r (n-r)*higherLoss m r G H) +
      mean r (upperTest m r G H)*avgSlack m r G H ≤
        ip r W U + upWeight m r * ip r V U := by
  have hr := f.hr
  have b := low_pos (by have := f.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have e := total_decomposition f.hm (by omega) f.within G H
  dsimp only [totalSlack] at e
  rw [split_pair] at e
  have t := (projected_fin hr f.room_all (upperTest m r G H)).1
  rw [← cost_scale f,scaled_energy f.hm (by omega) f.within] at t
  dsimp only
  apply (mul_le_mul_iff_right₀ b).mp
  linarith only [e,t]

theorem coeff_offset (f : Frame m r M T) (o : OnLine (m+1) r G H) :
    1 ≤ offset n m r (excess r G H) := by
  have hr := f.hr
  have d := rate_pos (by omega) f.within
  have b := low_pos (by have := f.hm; omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  rw [offset,one_le_div b]
  exact (Low.ordered_weight f.hm hr).trans (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (up_nonneg f.hm (by omega)) (excess_range f o.toPair).1)
      (by positivity)))

theorem mean_offset (f : Frame m r M T) (o : OnLine (m+1) r G H) :
    lowWeight (m+1) r ≤ 1+lowWeight m r*excess r G H-mean r (upperTest m r G H) := by
  have c := Low.ordered_weight f.hm f.hr
  have hr := f.hr
  have pos := low_pos f.hm (by omega : 2 ≤ r)
  have k := mul_nonneg (add_nonneg pos.le (sub_nonneg.mpr c)) (excess_range f o.toPair).1
  rw [o.test_average f.within.le,upWeight]
  linarith only [k]

theorem u_neg (f : Frame m r M T) (o : OnLine (m+1) r G H) :
    avgSlack m r G H ≤ 0 := by
  rw [reward_eq f o]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zeta_nn f))
    (sub_nonneg.mpr (excess_range f o.toPair).2)

#print axioms lower_total
#print axioms mean_offset
#print axioms coeff_offset
end Erdos1020.Slice.Traces.Peak
