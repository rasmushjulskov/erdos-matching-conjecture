import Erdos1020General.ChordVariance

/-! Spectral size of the first component and the unconditional
upper bounds for its energy. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H f : Row n → ℝ}

def energy (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  variance r (label k r G H)

theorem linear_size (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) :
    0 ≤ linearGram r f f ∧ linearGram r f f ≤ cov r f f := by
  have size : r < Fintype.card (Fin n) := by simpa
  refine ⟨EMC.Spec.nonneg _ _,sub_nonneg.mp ?_⟩
  rw [← rest_pair hr size]
  exact EMC.Spec.nonneg _ _

theorem label_lin (hk : 2 ≤ k) (hr : 2 ≤ r) (G : Family n) (H : Row n → ℝ) (X : Row n) :
    linPart r (upperTest k r G H) X =
      lowWeight (k+1) r * lin (label k r G H) X := by
  have pos := low_pos (by omega : 2 ≤ k+1) hr
  unfold linPart lin label price upperTest
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => (mul_div_cancel₀ _ pos.ne').symm

theorem scaled_energy (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n) (G : Family n) (H : Row n → ℝ) :
    linearGram r (upperTest k r G H) (upperTest k r G H) = lowWeight (k+1) r ^ 2 * energy k r G H := by
  rw [energy,variance_eq (by omega : 1 ≤ r) hn (label_zero _ _ _ _)]
  unfold linearGram ip dot mean
  rw [← avg_mul_left]
  refine avg_congr fun X _ => ?_
  rw [label_lin hk hr]
  ring

theorem Pair.quarter_energy (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hn : r < n) : lowWeight (k+1) r ^ 2 * energy k r G H ≤ 1/4 := by
  rw [← scaled_energy hk hr hn]
  exact (linear_size (by omega) hn _).2.trans (p.blend_prob hr k hk).quarter

theorem Pair.energy_cap (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hn : r < n) (hb : 1/3 ≤ lowWeight (k+1) r) : energy k r G H ≤ 9/4 := by
  have le : 1/9 ≤ lowWeight (k+1) r ^ 2 := by nlinarith only [hb]
  have pos := low_pos (by omega : 2 ≤ k+1) hr
  exact le_of_mul_le_mul_left ((p.quarter_energy hk hr hn).trans
    (by linarith only [le] : (1:ℝ)/4 ≤ lowWeight (k+1) r ^ 2 * (9/4))) (pow_pos pos _)

theorem OnLine.energy_bound (p : OnLine (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hn : r < n) : lowWeight (k+1) r ^ 2 * energy k r G H ≤
      varLimit n k r (excess r G H) (mean (r-1) H) := by
  rw [← scaled_energy hk hr hn]
  exact (linear_size (by omega) hn _).2.trans (p.test_variance (by omega) hn.le)

theorem OnLine.slack_mean (p : OnLine (k+1) r G H) (hn : r ≤ n) :
    avgSlack k r G H = -(lowWeight k r - lowWeight (k+1) r) * (1-excess r G H) /
      (rate n r * lowWeight (k+1) r) := by
  rw [avgSlack,p.test_average hn]
  ring

#print axioms Pair.energy_cap
#print axioms OnLine.energy_bound
#print axioms OnLine.slack_mean
end Erdos1020.Slice
