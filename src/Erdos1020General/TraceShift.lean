import Erdos1020General.TraceOrder

/-! Move an exterior point to the marked set. Nested averaging proves
monotonicity of all the conditional failure densities. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s p i j : ℕ} {M T A B X Y : Row n} {f : Row n → ℝ}

def Earlier (M T : Row n) := ∀ i ∈ M, ∀ j ∈ T, i < j

theorem Earlier.disjoint (h : Earlier M T) : Disjoint M T :=
  disjoint_left.mpr fun i hi ht => (lt_irrefl i) (h i hi i ht)

theorem one_more (sub : A ⊆ B) (size : B.card = A.card+1) :
    ∃ i ∈ B, i ∉ A ∧ insert i A = B := by
  have ne : ¬ B ⊆ A := fun v => by have := card_le_card v; omega
  obtain ⟨i,hi,off⟩ := not_subset.mp ne
  exact ⟨i,hi,off,eq_of_subset_of_card_le (insert_subset hi sub)
    (by rw [card_insert_of_notMem off,size])⟩

theorem exchange (h : Earlier M T) (dec : Decreasing f)
    (bm : B ⊆ M) (xt : X ⊆ T) (ab : A ⊆ B) (yx : Y ⊆ X)
    (sb : B.card = A.card+1) (sx : X.card = Y.card+1) :
    f (A ∪ X) ≤ f (B ∪ Y) := by
  obtain ⟨u,hu,ua,rfl⟩ := one_more ab sb
  obtain ⟨v,hv,vy,rfl⟩ := one_more yx sx
  have ux : u ∉ insert v Y := fun t => disjoint_left.mp h.disjoint (bm hu) (xt t)
  have va : v ∉ A := fun t =>
    disjoint_left.mp h.disjoint (bm (mem_insert_of_mem t)) (xt hv)
  have e := dec (A ∪ insert v Y) u v (h u (bm hu) v (xt hv))
    (mem_union_right _ hv) (fun t => (mem_union.mp t).elim ua ux)
  have t : (A ∪ insert v Y).erase v = A ∪ Y := by
    rw [union_insert,erase_insert (by simp [va,vy])]
  rwa [t,← insert_union] at e

theorem block_next (h : Earlier M T) (dec : Decreasing f) (ht : s ≤ T.card)
    (hi : i+1 ≤ s) (hm : i+1 ≤ M.card) :
    block s (i+1) M (fun X => 1-f X) T ≤ block s i M (fun X => 1-f X) T := by
  unfold block
  rw [← avg_inc_marginal hm (Nat.le_succ i)
    (fun A => avg (layer (s-i) T) fun X => 1 - f (A ∪ X))]
  refine avg_mono fun B hb => ?_
  obtain ⟨bm,sb⟩ := mem_powersetCard.mp hb
  have ne : (layer i B).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (avg (layer (s-(i+1)) T) _)]
  refine avg_mono fun A ha => ?_
  obtain ⟨ab,sa⟩ := mem_powersetCard.mp ha
  rw [← avg_inc_marginal (show s-i ≤ T.card by omega) (show s-(i+1) ≤ s-i by omega)]
  refine avg_mono fun X hx => ?_
  obtain ⟨xt,sx⟩ := mem_powersetCard.mp hx
  have ne' : (layer (s-(i+1)) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne' (1-f (A ∪ X))]
  refine avg_mono fun Y hy => sub_le_sub_left ?_ 1
  obtain ⟨yx,sy⟩ := mem_powersetCard.mp hy
  exact exchange h dec bm xt ab yx (by omega) (by omega)

theorem monotone_failure (h : Earlier M T) (dec : Decreasing f) (ht : s ≤ T.card)
    (e : i ≤ j) (hj : j ≤ min s M.card) :
    block s j M (fun X => 1-f X) T ≤ block s i M (fun X => 1-f X) T := by
  induction j,e using Nat.le_induction with
  | base => exact le_rfl
  | succ a _ ih => exact (block_next h dec ht (by omega) (by omega : a+1 ≤ M.card)).trans (ih (by omega))

theorem shift_loss (h : Earlier M T) (dec : Decreasing f) (hs : s ≤ p) (hp : p ≤ T.card) :
    hits s p M (fun X => 1-f X) T * (1-avoid s M.card T.card) ≤
      hits s T.card M (fun X => 1-f X) T * (1-avoid s M.card p) :=
  hits_order hs hp h.disjoint _ fun _ _ _ hj e =>
    monotone_failure h dec (hs.trans hp) e (mem_Icc.mp hj).2

#print axioms monotone_failure
#print axioms shift_loss
end Erdos1020.Slice.Traces
