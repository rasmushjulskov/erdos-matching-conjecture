import Erdos1020General.ChordSpectral

/-! Average the conditional inequality against a lower member.
The coefficient alpha is chosen to eliminate its own slack. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {Y : Row n}

def alpha (n k r : ℕ) := xParam k * upWeight k r / (rate n r * (1 - xParam k))

theorem alpha_range (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n) :
    0 < alpha n k r ∧ rate n r * alpha n k r ≤ upWeight k r := by
  have pos := rate_pos hr hn
  have up := up_pos hk hr
  have le : 0 < 1-xParam k := by linarith only [x_half hk]
  unfold alpha
  refine ⟨div_pos (mul_pos (x_pos hk) up) (mul_pos pos le),?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos pos le)]
  linarith only [mul_le_mul_of_nonneg_left (x_half hk) (mul_pos pos up).le]

theorem gap_K (hr : r ≤ Yᶜ.card) (G : Family n) (H : Row n → ℝ) :
    K r univ (gapField r G H) Y = K r univ (ind G) Y - K (r-1) univ H Y := by
  rw [← K_nested (S := univ) (X := Y) hr]
  exact avg_sub _ _ _

theorem lower_scale (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r < n)
    {g h : ℝ} (p : LowerBound k r g h) :
    alpha n k r * (g-h) ≤ lowWeight (k+1) r *
      ((upWeight k r - Score k r g h)/(rate n r * lowWeight (k+1) r)) := by
  have pos := rate_pos hr hn
  have t := low_pos (by omega : 2 ≤ k+1) hr
  have le : 0 < 1-xParam k := by linarith only [x_half hk]
  rw [alpha,div_mul_eq_mul_div,div_le_iff₀ (mul_pos pos le)]
  have he (z : ℝ) :
      lowWeight (k+1) r * (z / (rate n r * lowWeight (k+1) r)) * (rate n r * (1-xParam k)) =
        z * (1-xParam k) := by field_simp
  rw [he]
  change Score k r g h ≤ upWeight k r - xParam k * (upWeight k r - h) at p
  unfold Score upWeight at p ⊢
  linarith only [p]

theorem Pair.scaled_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (hy : 0 < H Y) :
    alpha n k r * extend Y (K r univ (gapField r G H)) ≤
      lowWeight (k+1) r * extend Y (slack k r G H) := by
  have room := (p.off_size_lower hk hr pop hy).2
  have a : r ≤ Yᶜ.card := by omega
  unfold slack
  rw [extend_K room,extend_affine room,K_test a,gap_K a]
  exact lower_scale hk hr (off_size hk hr pop).2.1 (p.off_lower hk hr pop ls Y hy)

theorem Pair.mixed_lower (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    alpha n k r * ip r (nested (r-1) H) (K r univ (gapField r G H)) ≤
      lowWeight (k+1) r * ip r (nested (r-1) H) (slack k r G H) := by
  have hn := (off_size hk hr pop).2.1.le
  rw [adj_extend (by omega) hn, adj_extend (by omega) hn]
  unfold ip dot
  rw [← avg_mul_left,← avg_mul_left]
  refine avg_mono fun Y _ => ?_
  by_cases hy : 0 < H Y
  · rw [mul_left_comm,mul_left_comm (lowWeight _ _)]
    exact mul_le_mul_of_nonneg_left (p.scaled_lower hk hr pop ls hy) hy.le
  have he := le_antisymm (le_of_not_gt hy) (p.range Y).1
  simp [he]

theorem Pair.gap_slack (p : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    0 ≤ ip r (gapField r G H) (slack k r G H) := by
  refine div_nonneg (sum_nonneg fun X hx => ?_) (Nat.cast_nonneg _)
  have ne := p.lift (by omega) hx
  by_cases h : X ∈ G
  · exact mul_nonneg (sub_nonneg.mpr ne.2) (p.localizes hk hr pop ls X h).1
  have e := le_antisymm (ne.2.trans (show ind G X ≤ 0 by simp [ind,h])) ne.1
  simp [gapField,ind,h,e]

#print axioms Pair.mixed_lower
#print axioms Pair.gap_slack
end Erdos1020.Slice
