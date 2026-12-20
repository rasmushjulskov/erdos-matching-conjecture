import Erdos1020General.WeightSharp

/-! Exact expressions for the two weights at the four-row step. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {r : ℕ}

theorem three_eq (j : ℕ) :
    lowWeight 3 (3+j) = (4*(j:ℝ)+10)/(9*j+23) := by
  apply inv_injective
  rw [← one_div,inv_b (by decide) (by omega),by_marks (m := 2) (by decide) (by omega)]
  norm_num [ratioM,prod_range_succ]
  ring_nf
  field_simp
  ring

theorem four_eq (j : ℕ) :
    lowWeight 4 (3+j) =
      (27*(j:ℝ)^2+135*j+168)/(64*(j:ℝ)^2+325*j+411) := by
  apply inv_injective
  rw [← one_div,inv_b (by decide) (by omega),by_marks (m := 3) (by decide) (by omega)]
  norm_num [ratioM,prod_range_succ]
  ring_nf
  field_simp
  ring

theorem four_bounds (hr : 3 ≤ r) :
    3/7 ≤ lowWeight 3 r ∧ lowWeight 3 r ≤ 4/9 ∧
    39/100 ≤ lowWeight 4 r ∧ 21/1000 ≤ lowWeight 3 r - lowWeight 4 r := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [three_eq,four_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;>
    apply sub_nonneg.mp <;> ring_nf <;> positivity

#print axioms three_eq
#print axioms four_eq
#print axioms four_bounds
end Erdos1020.Slice.Weights
