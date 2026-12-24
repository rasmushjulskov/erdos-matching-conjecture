import Erdos1020General.RankCoverCost

/-! The gap between adjacent weights supplies a strictly negative mean slack away from the clique. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

def reward (m r : ℕ) (e : ℝ) := gap m r*(1-e)/(2*(1+xParam m))

theorem weight_lower (hm : 2 ≤ m) (hr : 3 ≤ r) :
    lowWeight (m+1) r * (xParam m^2/(2*(1+xParam m))) ≤ lowWeight m r-lowWeight (m+1) r := by
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have z : xParam m^2/(2*(1+xParam m)) = 1/(2*(m:ℝ)*(m+1)) := by
    have e : 1+1/(m:ℝ) = ((m:ℝ)+1)/m := by field_simp
    rw [xParam,e]; field_simp
  have p := low_pos hm (by omega : 2 ≤ r)
  have u : (0:ℝ) < r-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [z,Weights.gap_identity hm (by omega)]
  exact mul_le_mul (le_mul_of_one_le_right b.le (le_add_of_nonneg_right (by positivity)))
    (Weights.ratio_low hm (by omega)) (by positivity) (by positivity)

theorem reward_bound (f : Frame m r M T) (hm : 4 ≤ m) (o : OnLine (m+1) r G H) :
    let e := excess r G H
    let x := xParam m
    (-x)*(1-e) ≤ avgSlack m r G H ∧ avgSlack m r G H ≤ -x*reward m r e := by
  dsimp only
  have hr := f.hr
  have h := (o.gap_prob (by omega)).mean_range
  rw [gap_mean f.within.le] at h
  have z := sub_nonneg.mpr h.2
  have g := gap_positive f.hm hr
  have x := x_pos f.hm
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have l := mul_le_mul_of_nonneg_right (weight_lower f.hm hr) z
  have u := mul_le_mul_of_nonneg_right (Weights.delta_cap hm (by omega : 2 ≤ r)) z
  rw [o.slack_mean f.within.le,rate_eq f.hm hr f.ground]
  have k := mul_pos (div_pos x g) b
  rw [le_div_iff₀ k,div_le_iff₀ k]
  constructor
  · have j : xParam m ≤ xParam m / gap m r :=
      le_div_self x.le g (sub_le_self _ (by positivity))
    have y := mul_le_mul_of_nonneg_left j (mul_nonneg (mul_nonneg x.le z) b.le)
    change _ ≤ lowWeight (m+1) r*xParam m^2*(1-excess r G H) at u
    linarith only [y,u]
  · have i : -xParam m*reward m r (excess r G H)*(xParam m/gap m r*lowWeight (m+1) r) =
        -(lowWeight (m+1) r*(xParam m^2/(2*(1+xParam m)))*(1-excess r G H)) := by
      unfold reward
      field_simp
    rw [i]
    linarith only [l]

theorem reward_pos (hm : 2 ≤ m) (hr : 3 ≤ r) {e : ℝ} (h : e ≤ 1) :
    0 ≤ reward m r e :=
  div_nonneg (mul_nonneg (gap_positive hm hr).le (sub_nonneg.mpr h))
    (mul_nonneg (by norm_num) (add_nonneg zero_le_one (x_pos hm).le))

#print axioms weight_lower
#print axioms reward_bound
end Erdos1020.Slice.Traces.Low
