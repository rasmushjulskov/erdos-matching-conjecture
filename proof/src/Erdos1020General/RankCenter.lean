import Erdos1020General.RankFlow
import Erdos1020General.RankRefund

/-! Keep the conditional variance in the deletion error. The two parts of the error are orthogonal. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

theorem projected_mean (hr : 1 ≤ r) (hn : r ≤ n) (J : Row n → ℝ) :
    mean (r-1) (fun Y => extend Y J) = mean r J := by
  rw [← JointAvg.upper r J,couples hr hn]
  rfl

theorem projected_square (hr : 1 ≤ r) (hn : r ≤ n) (J : Row n → ℝ) :
    ip (r-1) (fun Y => extend Y J) (fun Y => extend Y J) ≤ ip r J J := by
  have t := Outer.cut_eq hr hn J
  unfold Outer.cut at t
  have e := mul_left_cancel₀ (Outer.scale_pos hr hn).ne' t
  apply sub_nonneg.mp
  rw [← e]
  exact div_nonneg (sum_nonneg fun X _ => div_nonneg
    (sum_nonneg fun Y _ => sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem split_variance (hr : 1 ≤ r) (hn : r < n) (J D₀ : Row n → ℝ) (s : ℝ) :
    JointAvg r (fun X Y => (D₀ Y+s*Outer.increment J X Y)^2) =
      ip (r-1) D₀ D₀ + s^2*JointAvg r (fun X Y => Outer.increment J X Y ^ 2) := by
  rw [couples hr hn.le,couples hr hn.le]
  unfold ip dot
  rw [← avg_mul_left,← avg_add]
  apply avg_congr
  intro Y hy
  have e := Outer.jump_zero hn hy J
  have v := card_pos.mpr (Clip.space_free hn hy)
  have he := extend_constant (Y := Y) v (D₀ Y * D₀ Y)
  rw [← he,← add_zero (extend Y (fun _ => _*_) + _),← mul_zero (2*s*D₀ Y),← e]
  unfold extend
  rw [← avg_mul_left,← avg_mul_left,← avg_add,← avg_add]
  exact avg_congr fun I _ => by ring

variable (f : Frame m r M T)
include f

theorem eps_square (G : Family n) (H : Row n → ℝ) :
    ip (r-1) (eps m r G H) (eps m r G H) ≤
      avgSlack m r G H ^ 2 + xParam m^2*higherLoss m r G H := by
  let J := tail m r G H
  have hr := f.hr
  have z : avg (space (r-1) (Fin n)) (fun Y => extend Y J) = 0 :=
    (projected_mean (by omega) f.within.le J).trans (residual_mean f G H)
  have h := (projected_square (by omega) f.within.le J).trans (residual_bound f G H)
  have hn := f.within
  have e : (space (r-1) (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)
  apply le_trans _ (add_le_add (le_refl _) h)
  change ip (r-1) (fun Y => -avgSlack m r G H-extend Y J)
    (fun Y => -avgSlack m r G H-extend Y J) ≤ _
  simp only [ip,dot,← sq,sub_sq,avg_add,avg_sub,avg_mul_left,z,mul_zero,
    avg_const e,sub_zero,neg_sq,le_refl]

theorem noise_bound (hm : 3 ≤ m) (G : Family n) (H : Row n → ℝ) :
    JointAvg r (fun X Y => noise m r G H X Y ^ 2) ≤
      avgSlack m r G H ^ 2 + xParam m^2*higherLoss m r G H +
      odds m r^2*(2*(1-inclusion m r)*xParam m^2*higherLoss m r G H) := by
  have hr := f.hr
  unfold noise
  rw [split_variance (by omega) f.within]
  exact add_le_add (eps_square f G H)
    (mul_le_mul_of_nonneg_left (square_increment f hm G H) (sq_nonneg _))

#print axioms projected_square
#print axioms split_variance
#print axioms noise_bound
end Erdos1020.Slice.Traces.Low
