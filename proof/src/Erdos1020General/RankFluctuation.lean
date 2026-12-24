import Erdos1020General.RankDelete

/-! Scale the increment on the two coupled layers by the exact reciprocal loss. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Outer

theorem deletion_cost (f : Frame m r M T) (hm : 3 ≤ m) (G : Family n) (H : Row n → ℝ) :
    cut r (tail m r G H) ≤ 2*xParam m^2*higherLoss m r G H := by
  let J := rest r (upperTest m r G H)
  have hr := f.hr
  have hn := f.room_all
  have he : 2*r ≤ Fintype.card (Fin n) := by simpa
  have ht := van_rest (by omega : 0 < r) (by omega : r < Fintype.card (Fin n))
    (upperTest m r G H)
  have z := two_factors f hm
  have h := (cut_pair (by omega : 1 ≤ r) hn le_rfl z.1 (by decide : 1 ≤ 2) le_rfl ht).2
  have p := rate_pos (by omega) f.within
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have nn : 0 ≤ ip r J J := by
    exact div_nonneg (sum_nonneg fun X _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  rw [cut_tail f, div_le_iff₀ (by positivity),cut_K (by omega) (by omega)]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z.2 nn)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold J
  rw [rest_pair (by omega) (by omega),← cost_scale f]
  exact le_of_eq (by ring)

#print axioms deletion_cost
end Erdos1020.Slice.Traces.Low
