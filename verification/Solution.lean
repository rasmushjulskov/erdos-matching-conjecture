module

public import MatchingSpec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

public section

namespace Erdos1020

open Finset

private theorem upper {n r b : ℕ} {P : Finset (Finset (Fin n)) → Prop}
    (h : ∀ H ⊆ (univ : Finset (Fin n)).powersetCard r, P H → H.card ≤ b) :
    Hypergraph.extremalNumber n r P ≤ b := by
  classical
  exact Finset.sup_le fun H hH =>
    h H (mem_powerset.mp (mem_filter.mp hH).1) (mem_filter.mp hH).2

private theorem lower {n r : ℕ} {P : Finset (Finset (Fin n)) → Prop} {H}
    (sub : H ⊆ (univ : Finset (Fin n)).powersetCard r) (h : P H) :
    H.card ≤ Hypergraph.extremalNumber n r P := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr sub, h⟩)

/-- Erdős 1020 at matching size one. Any single edge is already such a matching. -/
theorem erdos_1020_one (r : ℕ) (hr : 3 ≤ r) (n : ℕ)
    (hrk : r * 1 - 1 ≤ n) :
    f n r 1 = max ((r * 1 - 1).choose r)
      (n.choose r - (n - 1 + 1).choose r) := by
  have hn : 1 ≤ n := by omega
  rw [Nat.mul_one, Nat.choose_eq_zero_of_lt (by omega : r - 1 < r),
    Nat.sub_add_cancel hn, Nat.sub_self, max_self]
  apply Nat.eq_zero_of_le_zero
  apply upper
  intro H _ hH
  apply Nat.le_of_not_gt
  intro hpos
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact hH
    ⟨{e}, Finset.singleton_subset_iff.mpr he, Finset.card_singleton e, by simp⟩

/-- Erdős 1020 at the smallest admissible population. Even the complete family
cannot fit `k` disjoint edges on `r * k - 1` vertices. -/
theorem erdos_1020_boundary (r : ℕ) (hr : 3 ≤ r) (k : ℕ) (hk : 0 < k) :
    f (r * k - 1) r k = max ((r * k - 1).choose r)
      ((r * k - 1).choose r - (r * k - 1 - k + 1).choose r) := by
  let n := r * k - 1
  let U := (univ : Finset (Fin n)).powersetCard r
  have count : U.card = n.choose r := by simp [U]
  have no : ¬ U.HasHypergraphMatching k := by
    rintro ⟨M, sub, hM, disj⟩
    have used : (M.biUnion id).card = r * k := by
      rw [card_biUnion (t := id) disj]
      calc
        _ = ∑ _e ∈ M, r := sum_congr rfl fun e he => (mem_powersetCard.mp (sub he)).2
        _ = r * k := by rw [sum_const, Nat.nsmul_eq_mul, hM, Nat.mul_comm]
    have room := card_finset_fin_le (M.biUnion id)
    have pos : 0 < r * k := Nat.mul_pos (by omega) hk
    change (M.biUnion id).card ≤ r * k - 1 at room
    omega
  rw [max_eq_left (Nat.sub_le _ _)]
  exact le_antisymm
    (upper fun _ sub _ => (card_le_card sub).trans count.le)
    (count.ge.trans (lower (Subset.refl U) no))

end Erdos1020
