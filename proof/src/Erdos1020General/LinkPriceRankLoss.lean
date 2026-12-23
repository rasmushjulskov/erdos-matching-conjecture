import Erdos1020General.LinkPriceRankStep

/-! The finite matching correction in the leading term of (8).
Pull out one limiting factor per draw and sum the relative deficits. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
variable {m r i j : ℕ} {a : ℝ}

theorem prod_losses (n : ℕ) (g : ℕ → ℝ) (h : ∀ i, 0 ≤ g i) (u : ∀ i, g i ≤ 1) :
    1-∑ i ∈ range n, g i ≤ ∏ i ∈ range n, (1-g i) ∧
      ∏ i ∈ range n, (1-g i) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,sum_range_succ]
    have w := mul_le_mul_of_nonneg_right ih.1 (sub_nonneg.mpr (u n))
    have z := mul_nonneg (sum_nonneg (s := range n) fun i _ => h i) (h n)
    exact ⟨by linarith only [w,z],
      (mul_le_mul_of_nonneg_right ih.2 (sub_nonneg.mpr (u n))).trans
        (by simpa only [one_mul] using sub_le_self 1 (h n))⟩

def shrink (m r i : ℕ) := (i:ℝ)/(r*(m*(r-1:ℝ)+i))

theorem shrink_sum (hm : 1 ≤ m) (hr : 3 ≤ r) :
    ∑ i ∈ range r, shrink m r i ≤ 1/(m:ℝ)/2 := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  calc
    _ ≤ ∑ i ∈ range r, (i:ℝ)/(r*(m*(r-1:ℝ))) := by
      exact sum_le_sum fun i _ => div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
    _ = _ := by rw [← sum_div,Weights.sum_index]; field_simp

theorem shrink_product (hm : 1 ≤ m) (hr : 3 ≤ r) :
    1/Slice.failure (m+1) r = lead r * ∏ i ∈ range r, (1-shrink m r i) := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [Weights.by_rank hm (by omega)]
  have l : lead r = ∏ _i ∈ range r, (1+1/((r:ℝ)-1)) := by rw [prod_const,card_range,lead]
  rw [l,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Weights.ratio,shrink]
  field_simp
  ring

theorem shrink_bounds (hm : 1 ≤ m) (hr : 3 ≤ r) :
    reciprocal (1-1/(m:ℝ)/2) r ≤ 1/lowWeight (m+1) r ∧
    1/lowWeight (m+1) r ≤ reciprocal 1 r := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have g : ∀ i, 0 ≤ shrink m r i := fun i => by unfold shrink; positivity
  have w : ∀ i, shrink m r i ≤ 1 := by
    intro i
    rw [shrink,div_le_one (by positivity)]
    exact (le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ r by exact_mod_cast (by omega : 1 ≤ r)))
  obtain ⟨a,b⟩ := prod_losses r _ g w
  rw [Weights.inv_b (by omega) (by omega),shrink_product hm hr,reciprocal,reciprocal]
  have z := (lead_pos hr).le
  have low := (sub_le_sub_left (shrink_sum hm hr) 1).trans a
  exact ⟨sub_le_sub_right (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left low z) _,
    sub_le_sub_right (by rw [one_mul]; exact mul_le_of_le_one_right z b) _⟩

#print axioms prod_losses
#print axioms shrink_sum
#print axioms shrink_product
#print axioms shrink_bounds
end Erdos1020.Slice.LinkPrice
