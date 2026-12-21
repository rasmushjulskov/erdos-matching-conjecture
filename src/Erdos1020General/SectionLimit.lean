import Erdos1020General.SectionLost

/-! Use the upper-slice multipliers above degree one both in the total
payoff and in the mean square difference of the two fields. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n} (f : Frame k r M T)
include f

theorem distance_limit (G : Family n) (H : Row n → ℝ) :
    mean r (distance k r G H) ≤
      xParam k^2*higherLoss k r G H + avgSlack k r G H ^ 2 := by
  have hr := f.hr
  have hk := f.hm
  have hn := f.room_all
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have lh := lo_bound hk hr f.ground
  have h := (projected_fin hr f.room_all (upperTest k r G H)).square_bound
    (hi_le_lo hr (by omega))
  apply (mul_le_mul_iff_right₀ (pow_pos b 2)).mp
  rw [distance_eq f,mul_add,mul_left_comm _ (xParam k ^ 2),cost_scale f]
  have e := f.field_centered G H
  have g := scaled_energy hk (by omega) f.within G H
  have a := (linear_size (by omega) f.within (upperTest k r G H)).2
  have d : lo r (n-r)^2 ≤ xParam k^2 :=
    pow_le_pow_left₀ (lo_nonneg _ _) lh 2
  have r1 := h.trans (mul_le_mul_of_nonneg_right d (sub_nonneg.mpr a))
  dsimp only at e
  rw [e,g] at r1
  rw [g]
  linarith only [r1]

theorem total_limit (hk : 3 ≤ k) (G : Family n) (H : Row n → ℝ) :
    let U := slack k r G H
    let V := gapField r G H
    let W := nested (r-1) H
    ip r W U + upWeight k r * ip r V U ≤
      lowWeight (k+1) r * (energy k r G H + xParam k ^ 2*higherLoss k r G H) +
      mean r (upperTest k r G H) * avgSlack k r G H := by
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have e := total_decomposition f.hm (by omega) f.within G H
  dsimp only [totalSlack] at e
  rw [split_pair] at e
  have h := (projected_fin hr f.room_all (upperTest k r G H)).2.1
  have a := (linear_size (by omega) f.within (upperTest k r G H)).2
  have t := h.trans (mul_le_mul_of_nonneg_right (hi_bound hk hr f.ground) (sub_nonneg.mpr a))
  rw [← cost_scale f,scaled_energy f.hm (by omega) f.within] at t
  dsimp only
  apply (mul_le_mul_iff_right₀ b).mp
  linarith only [e,t]

theorem pay_nonneg (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    0 ≤ ip r (gapField r G H) (slack k r G H) := by
  have hr := f.hr
  refine div_nonneg (sum_nonneg fun X hx => ?_) (Nat.cast_nonneg _)
  have h := p.lift (by omega) hx
  by_cases g : X ∈ G
  · exact mul_nonneg (sub_nonneg.mpr h.2) (p.localizes f.hm (by omega) f.ground ls X g).1
  have z : ind G X = 0 := by simp [ind,g]
  simp [gapField,z,le_antisymm (h.2.trans z.le) h.1]

#print axioms distance_limit
#print axioms total_limit
#print axioms pay_nonneg
end Erdos1020.Slice.Ordered.Sections
