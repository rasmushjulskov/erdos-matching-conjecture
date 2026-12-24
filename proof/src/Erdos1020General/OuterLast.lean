import Erdos1020General.OuterCouple

/-! The last mark maximizes the complementary field and minimizes the
mean slack. Compare the two laws on their common remaining marks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {s : ℕ} {a b : Fin n} {J : Row n} {f : Row n → ℝ}

theorem order_share (dec : Decreasing f) (ha : a ∉ J) (hb : b ∉ J)
    (ax : a ∉ X) (bx : b ∉ X) (ab : a < b) (s q : ℕ) :
    share s q (fun Y => 1-f Y) X (insert a J) ≤
    share s q (fun Y => 1-f Y) X (insert b J) := by
  rw [share,share,card_insert_of_notMem ha,card_insert_of_notMem hb]
  split
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine avg_mono fun Y hy => sub_le_sub_left ?_ 1
    have y := (mem_powersetCard.mp hy).1
    rw [insert_union,insert_union]
    exact dec.compare ab (by simp [ha,show a ∉ Y from fun h => ax (y h)])
      (by simp [hb,show b ∉ Y from fun h => bx (y h)])
  exact le_rfl

theorem order_draw (dec : Decreasing f) (hd : Disjoint M X) (sz : s ≤ X.card)
    (ha : a ∈ M) (hb : b ∈ M) (ab : a ≤ b) (q : ℕ) :
    draw s q (M.erase a) f X ≤ draw s q (M.erase b) f X := by
  rcases ab.eq_or_lt with rfl|v
  · exact le_rfl
  let R := (M.erase b).erase a
  have ar : a ∉ R := notMem_erase _ _
  have br : b ∉ R := fun h => notMem_erase b M (mem_erase.mp h).2
  have ai : insert a R = M.erase b := insert_erase (mem_erase.mpr ⟨v.ne,ha⟩)
  have bi : insert b R = M.erase a := by
    rw [show R = (M.erase a).erase b from erase_right_comm,insert_erase (mem_erase.mpr ⟨v.ne.symm,hb⟩)]
  rw [draw_raw sz,draw_raw sz,card_erase_of_mem ha,card_erase_of_mem hb]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← ai,← bi,raw_insert ar,raw_insert br]
  refine sum_le_sum fun J hJ => ?_
  have j := mem_powerset.mp hJ
  exact add_le_add le_rfl (order_share dec (fun h => ar (j h)) (fun h => br (j h))
    (disjoint_left.mp hd ha) (disjoint_left.mp hd hb) v s q)

theorem order_mark (p : Frame m r M T) (o : Pair (m+1) r G H) (l : Last M b)
    (ha : a ∈ M) (hx : X ⊆ T) (sz : r ≤ X.card) :
    atMark m r M T G H a X ≤ atMark m r M T G H b X := by
  have hr := p.hr
  have e := p.order.disjoint.mono_right hx
  exact add_le_add
    (mul_le_mul_of_nonneg_left (order_draw (decreasing_ind o.shifted) e sz ha l.mem (l.top a ha) _)
      (price_pos p.hm (by omega)).le)
    (order_draw o.dec e (by omega) ha l.mem (l.top a ha) _)

theorem order_average (p : Frame m r M T) (o : Pair (m+1) r G H) (l : Last M b)
    (hx : X ⊆ T) (sz : r ≤ X.card) :
    markMean m r M T G H X ≤ atMark m r M T G H b X := by
  rw [markMean,← avg_const (mark_ne p) (atMark m r M T G H b X)]
  exact avg_mono fun i hi => order_mark p o l hi hx sz

theorem order_shift (p : Frame m r M T) (o : Pair (m+1) r G H) (l : Last M b) (ha : a ∈ M) :
    markShift m r M T G H b ≤ markShift m r M T G H a := by
  have h := p.room
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (order_mark p o l ha (Subset.refl T) (by omega)) _)
    (x_pos p.hm).le

#print axioms order_share
#print axioms order_draw
#print axioms order_mark
#print axioms order_average
#print axioms order_shift
end Erdos1020.Slice.Traces.Outer
