import Erdos1020General.OppositeOrder

/-! A partition into three blocks. A selected first block kills the product
on the remaining two. Otherwise the complement inequality bounds its mean. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice
variable {n r : ℕ} {G : Family n} {H : Row n → ℝ} {X Z : Row n}

theorem Weights.two_eq (hr : 2 ≤ r) : lowWeight 2 r = 1/2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  apply inv_injective
  rw [← one_div,Weights.inv_b (by decide) (by omega),Weights.by_marks (m := 1) (by decide) (by omega)]
  norm_num [Weights.ratioM,prod_range_succ]
  ring_nf
  field_simp
  ring

namespace Ordered

def offProduct (r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  avg (layer r Xᶜ) fun Z => ind G Z * H (Xᶜ \ Z)

theorem disjoint_pair (p : Pair 3 r G H) (hr : 1 ≤ r) (hx : X ∈ G)
    (hz : Z ∈ G) (off : Z ⊆ Xᶜ) : H (Xᶜ \ Z) = 0 := by
  classical
  apply le_antisymm _ (p.range _).1
  apply le_of_not_gt
  intro good
  apply (mem_filter.mp (p.support _ good)).2.2
  have xz := subset_compl_iff_disjoint_left.mp off
  have ux : Disjoint X (Xᶜ \ Z) :=
    disjoint_left.mpr fun _ m t => (mem_compl.mp (mem_sdiff.mp t).1) m
  have uz : Disjoint Z (Xᶜ \ Z) :=
    disjoint_left.mpr fun _ m t => (mem_sdiff.mp t).2 m
  apply Rigidity.matching_insert (mem_filter.mpr ⟨hx,ux⟩)
    (card_pos.mp (by rw [p.uniform _ hx]; omega)) (k := 1)
  exact ⟨{Z},singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hz,uz⟩,xz.symm⟩),
    card_singleton _, by simp⟩

theorem product_zero (p : Pair 3 r G H) (hr : 1 ≤ r) (hx : X ∈ G) :
    offProduct r G H X = 0 := by
  unfold offProduct avg
  rw [sum_eq_zero, zero_div]
  intro Z hz
  by_cases a : Z ∈ G
  · rw [disjoint_pair p hr hx a (mem_powersetCard.mp hz).1,mul_zero]
  simp [ind,a]

theorem off_bound (p : Pair 3 r G H) (hr : 2 ≤ r) (pop : n = 3*r-1)
    (hx : X ∈ space r (Fin n)) :
    offProduct r G H X ≤
      (1-upperTest 2 r G H X)*(K r univ (upperTest 2 r G H) X)^2 := by
  have h := p.blend_prob hr 2 le_rfl _ hx
  by_cases selected : X ∈ G
  · rw [product_zero p (by omega) selected]
    exact mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg _)
  have miss : ind G X = 0 := by simp [ind,selected]
  have zero : nested (r-1) H X = 0 := le_antisymm
    ((p.lift (by omega) hx).2.trans_eq miss) (p.lift (by omega) hx).1
  have off : upperTest 2 r G H X = 0 := by simp [upperTest,blend,miss,zero]
  have size : r+(r-1) = Xᶜ.card := by
    rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hx).2]; omega
  rw [off,sub_zero,one_mul,K_test (by omega),Score,upWeight,Weights.two_eq hr]
  have w : offProduct r G H X ≤ K r univ (ind G) X * K (r-1) univ H X :=
    complementary size _ _ (decreasing_ind p.shifted) p.dec
  linarith only [w,sq_nonneg (K r univ (ind G) X - K (r-1) univ H X)]

theorem mean_product (hr : 2 ≤ r) (pop : n = 3*r-1)
    (G : Family n) (H : Row n → ℝ) :
    mean r (offProduct r G H) = ip r (ind G) (K r univ (nested (r-1) H)) := by
  have e := avg_disj_comm (univ : Row n) r r (fun X Z => ind G Z * H (Xᶜ \ Z))
  unfold mean space offProduct
  change (avg (layer r (univ : Row n)) fun X =>
    avg (layer r (univ \ X)) (fun Z => ind G Z * H (Xᶜ \ Z))) = _
  rw [e]
  refine avg_congr fun Z hz => ?_
  have size : r+(r-1) = (univ \ Z).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      (mem_powersetCard.mp hz).2]; omega
  rw [avg_mul_left, K_nested (by omega)]
  congr 1
  suffices (avg (layer r (univ \ Z)) fun X => H (Xᶜ \ Z)) =
      avg (layer (r-1) (univ \ Z)) H from this
  rw [← complement size H]
  apply avg_congr
  intro X _
  congr 1
  ext i
  simp [and_comm]

#print axioms Weights.two_eq
#print axioms off_bound
#print axioms mean_product
end Ordered
end Erdos1020.Slice
