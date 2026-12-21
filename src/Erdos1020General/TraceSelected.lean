import Erdos1020General.TraceDiscount

/-! The two-layer chord on removing the marks and one exterior point.
The positive support of the lower layer suffices. Increasing that
layer raises the link and only decreases the failure charge. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n k t m r : ℕ} {M T : Row n} {G L : Family n} {H : Row n → ℝ} {i : Fin n}

theorem completes_support (sub : L ⊆ Twin.eligible k r G) : Twin.Completes G L := by
  classical
  exact fun _ h => (mem_filter.mp (sub h)).2.1

theorem dec_support (h : Decreasing H) : Decreasing (ind (Positives H)) := by
  apply decreasing_ind
  intro i j ij X hx hj hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 (h X _ _ ij hj hi)⟩

theorem unprice (hk : 2 ≤ k) (ht : 2 ≤ t) {u v : ℝ} (h : lowWeight k t ≤ Score k t u v) :
    1 ≤ price k t * u + v := by
  apply le_of_mul_le_mul_left _ (low_pos hk ht)
  rw [mul_one,mul_add,← mul_assoc,price,mul_div_cancel₀ _ (low_pos hk ht).ne']
  exact h

theorem penalty_eq (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (1-lowerFail k t)*penalty k t = price k t*(1-failure k t) := by
  rw [← price_eq hk ht,penalty,mul_assoc,mul_div_cancel₀ _ (failure_pos hk ht).ne']

theorem selector_price (hk : 2 ≤ k) (ht : 2 ≤ t) {u v x y a b : ℝ}
    (h : lowWeight k t ≤ Score k t u v)
    (hu : u + failure k t*x ≤ failure k t+(1-failure k t)*a)
    (hv : v + lowerFail k t*y ≤ lowerFail k t+(1-lowerFail k t)*b) :
    (1-lowerFail k t)*x + lowerFail k t*y ≤
      (1-lowerFail k t)*(penalty k t*a + b) := by
  rw [mul_add (1-lowerFail k t),← mul_assoc,penalty_eq hk ht]
  linarith only [unprice hk ht h,hv,mul_le_mul_of_nonneg_left hu (price_pos hk ht).le,
    price_eq hk ht,congrArg (· * x) (price_eq hk ht)]

theorem Frame.select_at (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement (m+1) (r-1)) (hi : i ∈ T) :
    lowWeight (m+1) (r-1) ≤ Score (m+1) (r-1)
      (avg (layer (r-1) (T.erase i)) (exclude (T.erase i).card (insert i M) G))
      (avg (layer (r-1-1) (T.erase i)) (exclude (T.erase i).card (insert i M) (Positives H))) := by
  have t := p.hr
  have k := p.hm
  have sep := p.order.disjoint
  refine selector (by omega) (by omega) (by rw [card_erase_of_mem hi,p.pop])
    (by rw [card_insert_of_notMem (disjoint_right.mp sep hi),p.size])
    (disjoint_insert_left.mpr ⟨notMem_erase i T,sep.mono_right (erase_subset _ _)⟩)
    ls (completes_support o.pos_sub) ?_
  classical
  rintro Y hy _ ⟨A,sub,sz,dis⟩
  apply (mem_filter.mp (o.pos_sub hy)).2.2
  refine ⟨A,fun X hx => ?_,sz,dis⟩
  have z := mem_filter.mp (sub hx)
  exact mem_filter.mpr ⟨z.1,z.2.1⟩

theorem Frame.selected (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement (m+1) (r-1)) : SelectedLinks m r M T G H := by
  intro i hi
  have a := p.hm
  have h := p.hr
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r-1 := by omega
  have sz : (T.erase i).card = (m+1)*(r-1)-1 := by rw [card_erase_of_mem hi,p.pop]
  have z : M.card+(r-1) ≤ (T.erase i).card := by
    rw [sz,p.size,Nat.succ_mul]
    have := Nat.mul_le_mul_left m t
    omega
  have hm : 1 ≤ M.card := by rw [p.size]; omega
  have u := mean_discount hm z p.order hi (decreasing_ind o.shifted)
  have v := mean_discount hm (by omega : M.card+(r-1-1) ≤ (T.erase i).card)
    p.order hi (dec_support o.dec)
  have e0 : endpoint (T.erase i).card (r-1) M.card = failure (m+1) (r-1) := by
    rw [sz,p.size,failure,Nat.add_sub_cancel,endpoint]
  have e1 : endpoint (T.erase i).card (r-1-1) M.card = lowerFail (m+1) (r-1) := by
    rw [sz,p.size,← endpoint_lower k t,Nat.add_sub_cancel]
  dsimp only at u v
  rw [e0] at u
  rw [e1] at v
  have g : link (r-1) H T i ≤ link (r-1) (ind (Positives H)) T i :=
    avg_mono fun Y _ => o.dom _
  have f : single (r-1) M (ind (Positives H)) (T.erase i) ≤ single (r-1) M H (T.erase i) :=
    avg_mono fun J _ => avg_mono fun Y _ => sub_le_sub_left (o.dom _) 1
  apply selector_price k t (p.select_at o ls hi) u
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left g (lower_pos k t).le) _)
    (v.trans (add_le_add_right (mul_le_mul_of_nonneg_left f
      (sub_nonneg.mpr (lower_lt k t).le)) _))

#print axioms Frame.select_at
#print axioms Frame.selected
end Erdos1020.Slice.Traces
