import Erdos1020General.ChordRange

/-! Variance of the blend. The loss from lifting the lower row to
the upper layer is kept, including for a fractional lower family. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H f : Row n → ℝ}

def varLimit (n k r : ℕ) (e h : ℝ) :=
  let b := lowWeight (k+1) r
  let B := lowWeight k r
  (1-e) * ((1-b)*b + (B-b)^2 * e) - B^2 * (1-liftFactor n r) * h * (1-h)

theorem centered_square (hn : r ≤ n) (f : Row n → ℝ) :
    avg (space r (Fin n)) (fun X => (f X - mean r f)^2) = cov r f f := by
  have ne : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simpa)
  simp only [sub_sq,avg_add,avg_sub,avg_mul_right,avg_mul_left,avg_const ne]
  simp only [cov,ip,dot,sq,mean]
  ring

theorem lift_bound (hn : r ≤ n) (H : Row n → ℝ) :
    cov r (nested (r-1) H) (nested (r-1) H) ≤ liftFactor n r * cov (r-1) H H := by
  have h := nested_variance (Nat.sub_le r 1)
    (show r ≤ (univ : Finset (Fin n)).card by simpa) H
  rw [← centered_square hn,← centered_square ((Nat.sub_le r 1).trans hn),lower_identity hn]
  simpa only [liftFactor,space,mean,card_univ,Fintype.card_fin] using h

theorem Pair.lift_square (p : Pair k r G H) (hn : r ≤ n) :
    ip r (nested (r-1) H) (nested (r-1) H) ≤
      mean (r-1) H ^ 2 + liftFactor n r * mean (r-1) H * (1-mean (r-1) H) := by
  have prob : Probability (r-1) H := fun Y _ => p.range Y
  have pos : 0 ≤ liftFactor n r := by unfold liftFactor; positivity
  have h := (lift_bound hn H).trans (mul_le_mul_of_nonneg_left prob.variance_bound pos)
  unfold cov at h
  rw [lower_identity hn] at h
  linarith only [h]

theorem Pair.blend_square (p : Pair k r G H) (hr : 1 ≤ r)
    (hn : r ≤ n) (a b : ℝ) :
    ip r (blend r G H a b) (blend r G H a b) =
      a^2 * mean r (ind G) + (2*a*b) * mean (r-1) H +
      b^2 * ip r (nested (r-1) H) (nested (r-1) H) := by
  rw [← lower_identity hn H]
  unfold ip dot mean
  rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add,← avg_add]
  refine avg_congr fun X hx => ?_
  dsimp only [blend]
  by_cases g : X ∈ G
  · rw [ind,ite_eq_left g]
    ring
  have h := p.lift hr hx
  have e := le_antisymm (h.2.trans (show ind G X ≤ 0 by simp [ind,g])) h.1
  simp [ind,g,e]

theorem OnLine.test_average (p : OnLine (k+1) r G H) (hn : r ≤ n) :
    mean r (upperTest k r G H) =
      upWeight k r + (lowWeight k r - lowWeight (k+1) r) * (1 - excess r G H) := by
  rw [test_mean hn,Score,p.densities.1,p.densities.2]
  unfold upWeight
  ring

theorem OnLine.test_variance (p : OnLine (k+1) r G H) (hr : 1 ≤ r) (hn : r ≤ n) :
    cov r (upperTest k r G H) (upperTest k r G H) ≤
      varLimit n k r (excess r G H) (mean (r-1) H) := by
  rw [cov,p.test_average hn,upperTest,p.blend_square hr hn]
  have h := mul_le_mul_of_nonneg_left (p.lift_square hn) (sq_nonneg (lowWeight k r))
  rw [p.densities.1,p.densities.2]
  rw [p.densities.2] at h
  unfold varLimit upWeight at *
  dsimp only
  linarith only [h]

#print axioms lift_bound
#print axioms Pair.blend_square
#print axioms OnLine.test_variance
end Erdos1020.Slice
