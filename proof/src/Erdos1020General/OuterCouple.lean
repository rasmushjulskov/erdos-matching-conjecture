import Erdos1020General.OuterTrace

/-! Replace one exterior position by an earlier label. Use the same
fill with a uniform deletion when the new position is selected. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {s q : ℕ} {a : Fin n} {J : Row n} {f : Row n → ℝ}

theorem insert_fill (h : Earlier M X) (dec : Decreasing f) (sz : s ≤ X.card)
    (ha : a ∈ M) (hj : J ⊆ M) (z : a ∉ J) (d : J.card < s) :
    (avg (layer (s-(J.card+1)) X) fun Y => 1-f (insert a J ∪ Y)) ≤
    avg (layer (s-J.card) X) fun Y => 1-f (J ∪ Y) := by
  rw [← avg_inc_marginal (show s-J.card ≤ X.card by omega)
    (show s-(J.card+1) ≤ s-J.card by omega)]
  refine avg_mono fun Y hy => ?_
  obtain ⟨sub,sy⟩ := mem_powersetCard.mp hy
  have ne : (layer (s-(J.card+1)) Y).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (1-f (J ∪ Y))]
  refine avg_mono fun U hu => sub_le_sub_left ?_ 1
  obtain ⟨uy,su⟩ := mem_powersetCard.mp hu
  exact exchange h dec (insert_subset ha hj) sub (subset_insert _ _) uy
    (card_insert_of_notMem z) (by omega)

theorem swap_fill (h : Earlier M X) (dec : Decreasing f) (sz : s ≤ X.card)
    (ha : a ∈ M) (hj : J ⊆ M) (z : a ∉ J) (q : ℕ) :
    share s q (fun Y => 1-f Y) X J+share s q (fun Y => 1-f Y) X (insert a J) ≤
    share s (q+1) (fun Y => 1-f Y) X J := by
  unfold share
  rw [card_insert_of_notMem z]
  rcases lt_trichotomy J.card s with b|b|b
  · rw [ite_eq_left b.le,ite_eq_left (show J.card+1 ≤ s by omega),ite_eq_left b.le,
      show s-J.card = s-(J.card+1)+1 by omega,Nat.choose_succ_succ,Nat.cast_add,add_mul]
    have t := insert_fill h dec sz ha hj z b
    rw [show s-J.card = s-(J.card+1)+1 by omega] at t
    linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ)
      (q.choose (s-(J.card+1))))]
  · simp [b]
  · simp [b.not_ge,show ¬J.card+1 ≤ s by omega]

theorem replace_draw (h : Earlier M X) (dec : Decreasing f) (sz : s ≤ X.card)
    (ha : a ∈ M) (q : ℕ) :
    draw s (q+1) (M.erase a) f X ≤ draw s q M f X := by
  have e : (M.erase a).card+(q+1) = M.card+q := by
    rw [card_erase_of_mem ha]
    have := card_pos.mpr (show M.Nonempty from ⟨a,ha⟩)
    omega
  rw [draw_raw sz,draw_raw sz,e]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  have a0 := raw_insert (notMem_erase a M) X (fun Y => 1-f Y) s q
  rw [insert_erase ha] at a0
  rw [a0,raw]
  refine sum_le_sum fun J hJ => ?_
  have j := mem_powerset.mp hJ
  exact swap_fill h dec sz ha (j.trans (erase_subset _ _))
    (fun z => notMem_erase a M (j z)) q

theorem mark_le (p : Frame m r M T) (o : Pair (m+1) r G H) (ha : a ∈ M)
    (hx : X ⊆ T) (sz : r ≤ X.card) :
    atMark m r M T G H a X ≤ off m r M T G H X := by
  have hr := p.hr
  have h : Earlier M X := fun i hi j hj => p.order i hi j (hx hj)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (replace_draw h (decreasing_ind o.shifted) sz ha _)
      (price_pos p.hm (by omega)).le)
    (replace_draw h o.dec (by omega) ha _)

theorem delta_nonneg (p : Frame m r M T) (o : Pair (m+1) r G H)
    (hx : X ⊆ T) (sz : r ≤ X.card) : 0 ≤ delta m r M T G H X := by
  rw [delta]
  apply div_nonneg _ (x_pos p.hm).le
  apply sub_nonneg.mpr
  rw [markMean,← avg_const (mark_ne p) (off m r M T G H X)]
  exact avg_mono fun i hi => mark_le p o hi hx sz

#print axioms insert_fill
#print axioms swap_fill
#print axioms replace_draw
#print axioms mark_le
#print axioms delta_nonneg
end Erdos1020.Slice.Traces.Outer
