import Erdos1020General.SectionPacket
import Erdos1020General.RankGoal

/-! The higher-degree disjoint field and its first two moments. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable (f : Frame m r M T)
include f

theorem residual_mean (G : Family n) (H : Row n → ℝ) :
    mean r (tail m r G H) = 0 := by
  have ne : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using f.within.le)
  unfold tail mean
  rw [avg_sub,avg_sub,avg_const ne]
  change mean r _ - _ - mean r _ = _
  rw [f.mean_U,L_mean f,sub_self,sub_zero]

theorem residual_square (G : Family n) (H : Row n → ℝ) :
    let U := slack m r G H
    let u := avgSlack m r G H
    ip r (tail m r G H) (tail m r G H) = ip r U U - energy m r G H - u^2 := by
  let L := linear m r G H
  let U := slack m r G H
  let u := avgSlack m r G H
  let F := tail m r G H
  have a : ip r F F = ip r U U - 2*ip r U L + ip r L L -
      u * (mean r U-mean r L+mean r F) := by
    unfold ip dot mean
    rw [← avg_mul_left,← avg_sub,← avg_add,← avg_sub,← avg_add,← avg_mul_left,← avg_sub]
    exact avg_congr fun X _ => by dsimp only [F,U,L,u,tail]; ring
  dsimp only [F,U,L,u] at a
  dsimp only
  rw [a,LU f,L_sq f,residual_mean f,f.mean_U,L_mean f]
  ring

theorem residual_bound (G : Family n) (H : Row n → ℝ) :
    ip r (tail m r G H) (tail m r G H) ≤ xParam m^2*higherLoss m r G H := by
  have e := distance_limit f G H
  rw [distance_eq f] at e
  rw [residual_square f]
  linarith only [e]

def refund (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  let U := slack m r G H
  ip r (nested (r-1) H) U + upWeight m r * ip r (gapField r G H) U -
    lowWeight (m+1) r * energy m r G H - mean r (upperTest m r G H) * avgSlack m r G H

theorem spectral_row (hm : 3 ≤ m) (G : Family n) (H : Row n → ℝ) :
    let b := lowWeight (m+1) r
    let c := lo r (n-r)
    let x := xParam m
    b^2 * ip r (tail m r G H) (tail m r G H) ≤
      (c*x-c)*(b*refund m r G H) + c*(c*x)*(b^2*higherLoss m r G H) := by
  have hr := f.hr
  have h := (projected_range hm hr f.ground (upperTest m r G H)).2.2
  have l := scaled_energy f.hm (by omega) f.within G H
  have e := total_decomposition f.hm (by omega) f.within G H
  dsimp only [totalSlack] at e
  rw [split_pair] at e
  have t := f.field_centered G H
  dsimp only at t
  rw [← cost_scale f,t,l,← sub_eq_iff_eq_add'.mpr e] at h
  dsimp only [refund]
  rw [residual_square f]
  linarith only [h]

#print axioms residual_bound
#print axioms spectral_row
end Erdos1020.Slice.Traces.Low
