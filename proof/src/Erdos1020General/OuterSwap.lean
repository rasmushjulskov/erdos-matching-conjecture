import Erdos1020General.OuterVariance

/-! Compare two complementary rows by swapping one mark and one
exterior label. Averaging the remainder will control every point link. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {i j : Fin n} {Y : Row n} {s : ℕ} {f : Row n → ℝ}

theorem order_erase (d : Decreasing f) (hi : i ∈ Y) (hj : j ∈ Y) (ij : i < j)
    (hs : 1 ≤ s) :
    avg (layer s (Y.erase i)) f ≤ avg (layer s (Y.erase j)) f := by
  have ji := mem_erase.mpr ⟨ij.ne',hj⟩
  have ij' := mem_erase.mpr ⟨ij.ne,hi⟩
  rw [condition ji hs,condition ij' hs,card_erase_of_mem hi,card_erase_of_mem hj,
    erase_right_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  rw [link,link,erase_right_comm]
  refine avg_mono fun Z hz => d.compare ij ?_ ?_
  · have sub := (mem_powersetCard.mp hz).1
    exact fun h => notMem_erase i _ (sub h)
  · have sub := (mem_powersetCard.mp hz).1
    exact fun h => notMem_erase j _ (mem_erase.mp (sub h)).2

theorem swap_K (d : Decreasing f) (hi : i ∉ Y) (hj : j ∉ Y) (ij : i < j)
    (hs : 1 ≤ s) : K s univ f (insert i Y) ≤ K s univ f (insert j Y) := by
  have e (b : Fin n) : (univ : Row n) \ insert b Y = (univ \ Y).erase b := by
    ext z
    simp
  rw [K,K,e,e]
  exact order_erase d (by simp [hi]) (by simp [hj]) ij hs

theorem mark_K (p : Frame m r M T) (hi : i ∈ M) (hy : Y ∈ layer (r-1) T)
    (G : Family n) (H : Row n → ℝ) :
    K r T (atMark m r M T G H i) Y =
      price m r*K r univ (ind G) (insert i Y)+K (r-1) univ H (insert i Y) := by
  have hr := p.hr
  have ht := p.room
  have e : (M.erase i ∪ T) \ Y = (univ : Row n) \ insert i Y := by
    rw [← p.all]
    ext b
    have u : i ∉ T := disjoint_left.mp p.order.disjoint hi
    by_cases h : b = i
    · simp [h,u]
    simp [h]
  rw [atMark,show T.card-r+1 = T.card-(r-1) by omega,
    field_K (p.order.disjoint.mono_left (erase_subset i M)) hy (by omega),K,K,e]
  rfl

theorem row_order (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ M) (hj : j ∈ T)
    (hy : Y ∈ layer (r-1) (T.erase j)) :
    K r T (atMark m r M T G H i) Y ≤ K r T (off m r M T G H) (insert j Y) := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have hr := p.hr
  have ht := p.room
  have st := sub.trans (erase_subset _ _)
  have no : j ∉ Y := fun h => notMem_erase _ _ (sub h)
  have nd : i ∉ Y := fun h => disjoint_left.mp p.order.disjoint hi (st h)
  have h : insert j Y ∈ layer r T := mem_powersetCard.mpr
    ⟨insert_subset hj st,by rw [card_insert_of_notMem no];omega⟩
  rw [mark_K p hi (mem_powersetCard.mpr ⟨st,sz⟩),off,field_K p.order.disjoint h (by omega),p.all]
  have lt := p.order i hi j hj
  exact add_le_add (mul_le_mul_of_nonneg_left (swap_K (decreasing_ind o.shifted) nd no lt (by omega))
    (price_pos p.hm (by omega)).le) (swap_K o.dec nd no lt (by omega))

#print axioms order_erase
#print axioms swap_K
#print axioms mark_K
#print axioms row_order
end Erdos1020.Slice.Traces.Outer
