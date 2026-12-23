import Erdos1020General.OuterTariff

/-! Control the energy by one adjustable scalar in (0,1]. It is enough
to bound the total cost and the singleton cost from above. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

def normCost (M : Row n) (r : ℕ) (T : Row n) (v : Fin n → Row n → ℝ)
    (u : Row n → ℝ) :=
  avg (layer r T) (fun X => avg M fun i => (v i X-u X)^2)

theorem energy_eq (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) :
    let V := markMean m r M T G H
    energy m r M T G H =
      (avg (layer r T) fun X => (V X-V T)^2) + (m:ℝ)^2*normCost M r T (atMark m r M T G H) V := by
  intro V
  have t := p.room
  have u : r ≤ T.card := by omega
  have e : avg (layer r T) V = V T := by
    unfold V markMean atMark
    rw [avg_swap]
    simp only [field_mean u]
  have z (X) : balanceCost m r M T G H X =
      (V X-price m r)^2 + (m:ℝ)^2*(avg M fun i => (atMark m r M T G H i X-V X)^2) := by
    rw [balanceCost,penaltyAt,p.size]
    simp only [V,sub_sub_sub_cancel_right]
  have h := shift_square (powersetCard_nonempty.mpr u) V
  rw [e] at h
  rw [energy,avg_congr fun X _ => z X,avg_add,avg_mul_left,normCost,h]
  simp only [sub_sq,avg_add,avg_sub,avg_mul_left,avg_mul_right,avg_const (powersetCard_nonempty.mpr u),e]
  unfold V
  ring

def weightCap (C C₁ u : ℝ) := C+C₁*(1/u-1)
def energyCap (x C C₁ u s : ℝ) := 1+(1+x^2)*weightCap C C₁ u*(1+(u-1)*s)

theorem penalty_cap (p : Frame m r M T) {u C C₁ : ℝ} (hu : 0 < u) (u1 : u ≤ 1)
    (ct : totalCap m r ≤ C) (co : oneCap m r ≤ C₁) :
    tariff m r T (splitRate u 1) ≤ weightCap C C₁ u := by
  have a : 0 ≤ 1/u-1 := sub_nonneg.mpr (one_le_div hu |>.mpr u1)
  apply (tariff_bound p u 1 zero_lt_one).trans
  rw [weightCap,div_one]
  rw [div_eq_mul_inv (oneCap m r),← one_div u]
  linarith only [ct,mul_le_mul_of_nonneg_right co a]

theorem variance_bound (p : Frame m r M T) (o : OnLine (m+1) r G H) (hm : 96 ≤ m)
    (pos : 0 < mass m r G H T) {u C C₁ s : ℝ} (hu : 0 < u) (u1 : u ≤ 1)
    (ct : totalCap m r ≤ C) (co : oneCap m r ≤ C₁) (hs : s ≤ shareOne m r M T G H) :
    energy m r M T G H ≤ energyCap (xParam m) C C₁ u s*mass m r G H T := by
  have a := positive_rate hu zero_lt_one
  have b := tariff_nn p a
  have t := penalty_cap p hu u1 ct co
  have q := (single_budget p o pos).2.2.1
  have e : (1+(u-1)*shareOne m r M T G H) ≤ 1+(u-1)*s := by
    linarith only [mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr hs)]
  have l : 0 ≤ 1+(u-1)*s := le_trans (by
    linarith only [mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr q),hu]) e
  have v := levy_limit p o hm pos hu zero_lt_one
  have w := v.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (show 0 ≤ 1+xParam m^2 by positivity)) pos.le)
  refine (aggregate p o.toPair a).trans ?_
  have z := (mul_le_mul_of_nonneg_left w b).trans (mul_le_mul_of_nonneg_right t
    (mul_nonneg (mul_nonneg (by positivity) l) pos.le))
  rw [energyCap]
  linarith only [z]

#print axioms energy_eq
#print axioms penalty_cap
#print axioms variance_bound
end Erdos1020.Slice.Traces.Outer
