import Erdos1020General.RankTransport

/-! An exact covariance formula with the old centered product at the comparison weight. The last term uses the uncentered nonnegative parent slack. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def diffScale (m r : ℕ) := gap m r/(normF m r*(1-xParam m))

def corr (m r : ℕ) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  energy m r G H+K r univ (prod m r G H) Y-
    xParam m*rate n r*linear m r G H Y*Z m r G H Y

theorem diff_one (hm : 2 ≤ m) (hr : 3 ≤ r) : 1 ≤ diffScale m r := by
  have x := x_pos hm
  have b := sub_pos.mpr (lt_of_le_of_lt (x_half hm) (by norm_num : (1:ℝ)/2 < 1))
  have a : 0 ≤ remR r := by unfold remR Ordered.Sections.R; positivity
  rw [diffScale,le_div_iff₀ (mul_pos (Ordered.Sections.factor_pos _ _) b),one_mul]
  have z : gap m r = 1-xParam m+xParam m*remR r := by
    rw [remR,R_eq hr,gap,xParam]; ring
  rw [z]
  change (1+xParam m*remR r)*(1-xParam m) ≤ _
  linarith only [mul_nonneg (sq_nonneg (xParam m)) a]

variable (f : Frame m r M T)
include f

theorem response_K (G : Family n) (H : Row n → ℝ) {Y : Row n} (hy : Y ∈ space (r-1) (Fin n)) :
    let b := lowWeight (m+1) r
    let L := linear m r G H
    rate n r*b*response m r G H Y =
      -extend Y (fun X => Outer.increment L X Y * K r univ (upperTest m r G H) X) := by
  have hr := f.hr
  have hm := f.hm
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have a := rate_pos (by omega) f.within
  let c := upWeight m r-rate n r*lowWeight (m+1) r*Z m r G H Y
  have z := Outer.jump_zero f.within hy (linear m r G H)
  dsimp only [response]
  rw [← zero_sub,← mul_zero c,← z]
  unfold extend
  rw [← avg_mul_left,← avg_mul_left,← avg_sub]
  apply avg_congr
  intro I _
  let X := Y ∪ I
  change _ * (Outer.increment _ X Y * (slack m r G H X-Z m r G H Y)) = _
  unfold c
  rw [slack]
  field_simp
  <;> ring

theorem raw_response (G : Family n) (H : Row n → ℝ) {Y : Row n} (hy : Y ∈ space (r-1) (Fin n)) :
    ((m:ℝ)-1)*r*rate n r * response m r G H Y = corr m r G H Y := by
  have hr := f.hr
  have hm := f.hm
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have c := centered_transport f G H (upperTest m r G H) hy
  dsimp only at c
  rw [off_prod f G H hy,z_value f G H hy] at c
  apply mul_left_cancel₀ b.ne'
  have e := response_K f G H hy
  dsimp only at e
  unfold corr
  linear_combination ((m:ℝ)-1)*r * e - c

theorem response_factor :
    inclusion m r*diffScale m r*(((m:ℝ)-1)*r*rate n r) = odds m r := by
  have hm := f.hm
  have hr := f.hr
  have g := gap_positive hm hr
  have b := Ordered.Sections.factor_pos m r
  have a : (0:ℝ) < m-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  rw [diffScale,odds_eq hr,inclusion,remR,R_eq hr,rate_eq hm hr f.ground,xParam]
  rw [show 1-1/(m:ℝ) = ((m:ℝ)-1)/m by field_simp]
  unfold normF
  field_simp

theorem response_id (G : Family n) (H : Row n → ℝ) {Y : Row n} (hy : Y ∈ space (r-1) (Fin n)) :
    odds m r * response m r G H Y = inclusion m r*diffScale m r*corr m r G H Y := by
  rw [← response_factor f,mul_assoc _ (((m:ℝ)-1)*r*rate n r),raw_response f G H hy]

#print axioms diff_one
#print axioms response_id
end Erdos1020.Slice.Traces.Low
