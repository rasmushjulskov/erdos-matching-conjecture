import Erdos1020General.OppositeOrder

/-! Disjoint samples of possibly unequal sizes from a subpopulation.
An ordered function of the first sample has nonpositive covariance with
an ordered function of the second. The first need only be ordered locally. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n r t u : ℕ} {S : Row n} {f g : Row n → ℝ} {a : Fin n}

theorem Decreasing.average (d : Decreasing g) (ht : 1 ≤ t) :
    Decreasing (nested t g) := by
  intro X i j lt hj hi
  have off : i ∉ X.erase j := fun h => hi (mem_of_mem_erase h)
  conv_lhs => rw [← insert_erase hj]
  unfold nested
  rw [avg_insert _ j (notMem_erase _ _) _ ht, avg_insert _ i off _ ht]
  apply add_le_add_left
  refine mul_le_mul_of_nonneg_left (avg_mono ?_) (by positivity)
  intro Y hY
  have sub := (mem_powersetCard.mp hY).1
  exact d.compare lt (fun h => off (sub h)) (fun h => notMem_erase _ _ (sub h))

namespace Ordered.Sections

theorem away (ht : 1 ≤ t) (room : r+t ≤ S.card) (hf : Left S f) (hg : Decreasing g) :
    dot (layer r S) f (K t S g) ≤ avg (layer r S) f * avg (layer t S) g := by
  have ne : (layer r S).Nonempty := powersetCard_nonempty.mpr (by omega)
  have h := positive S r (by omega) _ _ hf (left_compl S (hg.average ht))
  simp_rw [mul_sub,mul_one] at h
  unfold nested at h
  rw [avg_sub, avg_const ne, avg_disj_marginal _ _ _ room, avg_sub] at h
  unfold dot K
  linarith only [h]

theorem through (ht : 1 ≤ t) (room : r+t ≤ S.card) (off : a ∉ S)
    (hf : Decreasing f) (hg : Decreasing g) :
    dot (layer r S) (fun Z => f (insert a Z)) (K t S g) ≤
      avg (layer r S) (fun Z => f (insert a Z)) * avg (layer t S) g := by
  have h : Left univ f := fun _ _ _ _ lt _ _ => hf.compare lt
  exact away ht room (h.insertFirst (subset_univ _) (mem_univ _) off) hg

theorem shorten_right (room : r+t ≤ S.card) (hu : u ≤ t) (f g : Row n → ℝ) :
    dot (layer r S) f (K t S (nested u g)) = dot (layer r S) f (K u S g) := by
  refine avg_congr fun X hx => congrArg (f X * ·) ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  exact avg_inc_marginal (by rw [card_sdiff_of_subset sub,sz]; omega :
    t ≤ (S \ X).card) hu g

theorem shorten_left (room : r+t ≤ S.card) (hu : u ≤ r) (f g : Row n → ℝ) :
    dot (layer r S) (nested u f) (K t S g) = dot (layer u S) f (K t S g) := by
  rw [comm _ (nested u f),dotK,comm _ _ g]
  rw [shorten_right (by omega : t+r ≤ S.card) hu,comm _ g,dotK,comm]

theorem shorten_both (room : r+r ≤ S.card) (hu : u ≤ r) (f g : Row n → ℝ) :
    dot (layer r S) (nested u f) (K r S (nested u g)) =
      dot (layer u S) f (K u S g) := by
  rw [shorten_left room hu,shorten_right (by omega : u+r ≤ S.card) hu]

theorem correlation (ht : 1 ≤ t) (room : t+t ≤ S.card) (off : a ∉ S)
    (hf : Decreasing f) (hg : Decreasing g) (c : ℝ) (hc : 0 ≤ c) :
    let F := fun Z => f (insert a Z)
    0 ≤ (avg (layer t S) g * avg (layer (t-1) S) F -
      dot (layer t S) (nested (t-1) F) (K t S g)) / c := by
  dsimp only
  rw [shorten_left room (Nat.sub_le t 1),mul_comm]
  exact div_nonneg (sub_nonneg.mpr (through ht (by omega) off hf hg)) hc

#print axioms shorten_both
#print axioms correlation

#print axioms away
#print axioms through
end Ordered.Sections
end Erdos1020.Slice
