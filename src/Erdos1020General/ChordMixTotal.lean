import Erdos1020General.ChordMix

/-! The mixed quantity M = b <T,U>. We eliminate the smaller
complementary problem and use the degree-two eigenvalue bound on
V = G - H-hat. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def totalSlack (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  lowWeight (k+1) r * ip r (upperTest k r G H) (slack k r G H)

def mixBound (k r : ℕ) (e : ℝ) :=
  (1-xParam k*(1/(r:ℝ))) * (1+xParam k) * upWeight k r ^ 2 * e * (1-e)

theorem split_test (k r : ℕ) (G : Family n) (H : Row n → ℝ) :
    upperTest k r G H =
      fun X => nested (r-1) H X + upWeight k r * gapField r G H X := by
  ext X
  unfold upperTest blend upWeight gapField
  ring

theorem split_pair (k r : ℕ) (G : Family n) (H f : Row n → ℝ) :
    ip r (upperTest k r G H) f = ip r (nested (r-1) H) f +
      upWeight k r * ip r (gapField r G H) f := by
  unfold ip
  rw [split_test,EMC.Spec.add,EMC.Spec.scale]

theorem slack_pair (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n)
    (G : Family n) (H f : Row n → ℝ) :
    rate n r * lowWeight (k+1) r * ip r f (slack k r G H) =
      upWeight k r * mean r f - ip r (upperTest k r G H) (K r univ f) := by
  have pos := rate_pos hr hn
  have bpos := low_pos (by omega : 2 ≤ k+1) hr
  unfold ip mean space
  rw [comm _ (upperTest k r G H),dotK]
  unfold dot
  rw [← avg_mul_left,← avg_mul_left,← avg_sub]
  refine avg_congr fun X _ => ?_
  unfold slack
  field_simp

theorem Pair.mixed_alpha (p : Pair (k+1) r G H)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    let V := gapField r G H
    alpha n k r * upWeight k r * (mean r V - ip r (K r univ V) V) ≤ totalSlack k r G H := by
  let V := gapField r G H
  have hn := (off_size hk hr pop).2.1
  have a := alpha_range hk hr hn
  have lower := p.mixed_lower hk hr pop ls
  have w := mul_nonneg (mul_nonneg (sub_nonneg.mpr a.2) (low_pos (by omega : 2 ≤ k+1) hr).le)
    (p.gap_slack hk hr pop ls)
  have e := slack_pair hk hr hn G H V
  rw [split_pair] at e
  have sym : ip r V (K r univ V) = ip r (K r univ V) V := comm _ _ _
  rw [sym] at e
  dsimp only [totalSlack]
  rw [split_pair]
  unfold V at e
  linarith only [w,lower,congrArg (alpha n k r * ·) e]

theorem scaled_alpha (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (e : ℝ) :
    alpha n k r * upWeight k r * ((1-xParam k ^ 2)*e*(1-e)) = mixBound k r e := by
  have nz : 0 < 1-xParam k := by linarith only [x_half hk]
  have pos := rate_pos hr (off_size hk hr pop).2.1
  have identity : xParam k / rate n r = 1-xParam k*(1/(r:ℝ)) := inverse_rate hk hr pop
  rw [mixBound,← identity,alpha]
  field_simp
  ring

theorem Pair.mixed_total (p : Pair (k+1) r G H) (hk : 3 ≤ k) (hr : 3 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    mixBound k r (excess r G H) ≤ totalSlack k r G H := by
  have h : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  have hn := (off_size h t pop).2.1
  rw [← gap_mean hn.le,← scaled_alpha h t pop]
  exact (mul_le_mul_of_nonneg_left ((p.gap_prob (by omega)).away hk hr pop)
    (mul_pos (alpha_range h t hn).1 (up_pos h t)).le).trans (p.mixed_alpha h t pop ls)

#print axioms slack_pair
#print axioms Pair.mixed_alpha
#print axioms Pair.mixed_total
end Erdos1020.Slice
