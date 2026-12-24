import Erdos1020General.RankPoint

/-! In the shift of the cut the full second-degree multiplier matters. Use its exact size in the gap-field covariance. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

theorem spectral_size (f : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    ip r (tail m r G H) (tail m r G H) ≤ lo r (n-r)^2*higherLoss m r G H := by
  have hr := f.hr
  have hm := f.hm
  have hn := f.room_all
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have h := (projected_fin hr f.room_all (upperTest m r G H)).square_bound
    (hi_le_lo hr (by omega))
  apply (mul_le_mul_iff_right₀ (pow_pos b 2)).mp
  rw [mul_left_comm _ (lo r (n-r) ^ 2),cost_scale f,residual_square f]
  have e := f.field_centered G H
  have g := scaled_energy hm (by omega) f.within G H
  dsimp only at e
  rw [e,g] at h
  rw [g]
  linarith only [h]

theorem gap_size (f : Frame m r M T) (p : Pair (m+1) r G H) :
    let V := gapField r G H
    cov r V V ≤ excess r G H * (1-excess r G H) := by
  have hr := f.hr
  have h := (p.gap_prob (by omega)).variance_bound
  rwa [gap_mean f.within.le] at h

theorem gap_residual (f : Frame m r M T) (p : Pair (m+1) r G H) {t : ℝ} (t0 : 0 ≤ t)
    (h : lo r (n-r)^2*higherLoss m r G H * (excess r G H * (1-excess r G H)) ≤ t^2) :
    -t ≤ ip r (gapField r G H) (tail m r G H) := by
  let V := gapField r G H
  let J := tail m r G H
  have hr := f.hr
  have q := (p.gap_prob (by omega)).mean_range
  rw [gap_mean f.within.le] at q
  have u := mul_nonneg q.1 (sub_nonneg.mpr q.2)
  have z : (ip r J V)^2 ≤ t^2 :=
    (Outer.ip_center f.within.le J V (residual_mean f G H)).trans
      ((mul_le_mul_of_nonneg_left (gap_size f p) (nonneg _ _)).trans
        ((mul_le_mul_of_nonneg_right (spectral_size f G H) u).trans h))
  have a := (abs_le.mp (le_of_sq_le_sq (by rwa [sq_abs] : |ip r J V|^2 ≤ t^2) t0)).1
  unfold ip
  rw [comm]
  exact a

theorem gap_projection (f : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let L := linear m r G H
    lowWeight (m+1) r*energy m r G H =
      gap m r * ip (r-1) H L + upWeight m r * ip r (gapField r G H) L := by
  have hr := f.hr
  let L := linear m r G H
  have z : ip r (upperTest m r G H) L =
      ip r (nested (r-1) H) L + upWeight m r * ip r (gapField r G H) L := by
    unfold ip dot
    rw [← avg_mul_left,← avg_add]
    refine avg_congr fun X _ => ?_
    unfold upperTest blend gapField upWeight
    ring
  dsimp only
  rw [← LT f,z,adj_extend (by omega) f.within.le]
  congr 1
  unfold ip dot
  rw [← avg_mul_left]
  refine avg_congr fun Y hy => ?_
  dsimp only [L]
  rw [label_extend f G H hy]
  ring

#print axioms spectral_size
#print axioms gap_residual
#print axioms gap_projection
end Erdos1020.Slice.Traces.Low
