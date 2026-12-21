import Erdos1020General.SectionAway

/-! Two estimates for the average slack over extensions of a lower row.
Algebra is performed before dividing by the common positive denominator. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def value (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  upWeight k r - K r univ (upperTest k r G H) X

theorem value_eq (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (G : Family n) (H : Row n → ℝ) (X : Row n) :
    den n k r * slack k r G H X = value k r G H X :=
  mul_div_cancel₀ _ (den_pos hk hr pop).ne'

theorem extension (room : 1+r ≤ Yᶜ.card) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    extend Y (value k r G H) = value k r G H Y := by
  have ne : (layer 1 Yᶜ).Nonempty := powersetCard_nonempty.mpr (by omega)
  unfold value
  rw [← extend_K room]
  unfold extend
  rw [avg_sub,avg_const ne]

theorem through_lower (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) (hy : 0 < H Y) :
    1/(k:ℝ) * (upWeight k r - K (r-1) univ H Y) ≤ extend Y (value k r G H) := by
  have room := (p.off_size_lower hk hr pop hy).2
  have h := p.off_lower hk hr pop ls Y hy
  rw [extension room, value,K_test (by omega : r ≤ Yᶜ.card)]
  unfold LowerBound at h
  linarith only [h]

theorem paid (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) (hy : 0 < H Y)
    (out : a ∉ Y) (last : ∀ i ∉ insert a Y, i < a) :
    lowWeight k r * K (r-1) (univ.erase a) (delta a G H) Y ≤ value k r G H (insert a Y) := by
  rw [← value_eq hk hr pop]
  have h := retained hk hr pop ls p hy out last
  rw [div_mul_eq_mul_div] at h
  exact (div_le_iff₀' (den_pos hk hr pop)).mp h

theorem saved {B x U D : ℝ} (hb : 0 < B) (h1 : B ≤ 1) (hx : 0 ≤ x)
    (h : B*D ≤ U) :
    (1-x/B)*U ≤ (1-x)*U - x*((1-B)*D) := by
  apply (mul_le_mul_iff_right₀ hb).mp
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hx (sub_nonneg.mpr h1))]

def penalty (k r : ℕ) (a : Fin n) (H : Row n → ℝ) (Y : Row n) :=
  (1-lowWeight k r * R r) * K (r-1) (univ.erase a) H Y +
    lowWeight k r * R r * K (r-1) (univ.erase a) (liftPart r a H) Y

theorem away_lower (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) (hy : 0 < H Y)
    (out : a ∉ Y) (last : ∀ i ∉ insert a Y, i < a) :
    (1-1/(k:ℝ)/lowWeight k r) * value k r G H (insert a Y) +
      (1/(k:ℝ)) * (upWeight k r - penalty k r a H Y) ≤ extend Y (value k r G H) := by
  have card := p.pos_uniform Y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  have pay := paid hk hr pop ls p hy out last
  have le : lowWeight k r ≤ 1 := sub_nonneg.mp (up_nonneg hk hr)
  have h := saved (low_pos hk hr) le (by positivity : 0 ≤ 1/(k:ℝ)) pay
  rw [extension (p.off_size_lower hk hr pop hy).2]
  unfold value at h ⊢
  rw [split_K hk hr pop card out,K_part k hr]
  unfold penalty
  unfold upWeight at h ⊢
  linarith only [h]

#print axioms through_lower
#print axioms away_lower
end Erdos1020.Slice.Ordered.Sections
