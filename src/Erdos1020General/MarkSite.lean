import Erdos1020General.MarkPaid

/-! A point charge dominates the parts from zero and one mark.
Their exact contributions are a link and a singleton hit probability. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s r : ℕ} {M T : Row n} {f : Row n → ℝ} {i : Fin n}

def atMiss (f : Row n → ℝ) (i : Fin n) (X : Row n) := (1-f X)*atLabel i X

theorem atMiss_nn (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (i : Fin n) (X : Row n) :
    0 ≤ atMiss f i X :=
  mul_nonneg (sub_nonneg.mpr (rf X).2) (by unfold atLabel; split <;> norm_num)

theorem Frame.site_parts (p : Frame m r M T) (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hs : 1 ≤ s) (i : Fin n) :
    avoid s M.card T.card * avg (layer s T) (atMiss f i) +
      chance s M.card T.card 1 * block s 1 M (atMiss f i) T ≤ missSite s f i := by
  have hm := p.hm
  have h : 1 ≤ M.card := by rw [p.size]; omega
  change _ ≤ avg (layer s univ) (atMiss f i)
  rw [← p.all,sampling p.order.disjoint]
  apply add_le_add_right
  exact single_le_sum (f := fun d => chance s M.card T.card d * block s d M (atMiss f i) T)
    (fun d _ => mul_nonneg (chance_nn _ _ _ _)
      (div_nonneg (sum_nonneg fun J _ => div_nonneg
        (sum_nonneg fun X _ => atMiss_nn rf i (J ∪ X)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    (mem_Icc.mpr ⟨le_rfl,le_min hs h⟩)

theorem mark_block (hd : Disjoint M T) (hi : i ∈ M) (s : ℕ) (f : Row n → ℝ) :
    block s 1 M (atMiss f i) T = lastCost s i f T / M.card := by
  rw [block,layer,powersetCard_one,K5M2.avg_map,avg,sum_eq_single_of_mem i hi]
  · congr 1
    refine avg_congr fun X _ => ?_
    simp [atMiss,atLabel,worst]
  intro j _ ne
  have e : ∀ X ∈ layer (s-1) T, atMiss f i ({j} ∪ X) = 0 := by
    intro X hx
    have ix := disjoint_left.mp (hd.mono_right (mem_powersetCard.mp hx).1) hi
    simp [atMiss,atLabel,ne.symm,ix]
  exact (avg_congr e).trans (by simp [avg])

theorem Frame.mark_part (p : Frame m r M T) (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hs : 1 ≤ s) (hi : i ∈ M) :
    chance s M.card T.card 1 * lastCost s i f T ≤ (m:ℝ) * missSite s f i := by
  have h := p.site_parts rf hs i
  have hm := p.hm
  rw [mark_block p.order.disjoint hi,← mul_div_assoc,p.size] at h
  have z : 0 ≤ avoid s m T.card * avg (layer s T) (atMiss f i) :=
    mul_nonneg (by unfold avoid; positivity)
      (div_nonneg (sum_nonneg fun X _ => atMiss_nn rf i X) (Nat.cast_nonneg _))
  rw [p.size,mul_comm (m:ℝ),← div_le_iff₀ (by positivity)]
  exact (le_add_of_nonneg_left z).trans h

theorem site_avg (hi : i ∈ T) (hs : 1 ≤ s) (f : Row n → ℝ) :
    avg (layer s T) (fun X => f X*atLabel i X) = (s:ℝ)/T.card * link s f T i := by
  have z : avg (layer s (T.erase i)) (fun X => f X*atLabel i X) = 0 := by
    rw [avg,sum_eq_zero,zero_div]
    intro X hx
    have miss : i ∉ X := fun h => notMem_erase i T ((mem_powersetCard.mp hx).1 h)
    simp [atLabel,miss]
  rw [condition hi hs,z]
  simp [link,atLabel]

theorem site_zero (hi : i ∈ T) (hs : 1 ≤ s) (ht : s ≤ T.card) (f : Row n → ℝ) :
    avg (layer s T) (atMiss f i) = (s:ℝ)/T.card * (1-link s f T i) := by
  have v : s-1 ≤ (T.erase i).card := by rw [card_erase_of_mem hi]; omega
  unfold atMiss
  rw [site_avg hi hs (fun X => 1-f X),link,link,avg_sub,avg_const (powersetCard_nonempty.mpr v)]

theorem site_one (hd : Disjoint M T) (hi : i ∈ T) (hs : 2 ≤ s) (f : Row n → ℝ) :
    block s 1 M (atMiss f i) T = hitCost s M f T i := by
  rw [hitCost,← site_avg hi (by omega : 1 ≤ s-1),block,avg_swap]
  refine avg_congr fun X _ => ?_
  rw [layer,powersetCard_one,K5M2.avg_map,failed,← avg_mul_right]
  refine avg_congr fun j hj => ?_
  have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp hd hj hi
  simp [atMiss,atLabel,ne]

theorem Frame.ordinary_part (p : Frame m r M T) (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hs : 2 ≤ s) (ht : s ≤ T.card) (hi : i ∈ T) :
    avoid s M.card T.card * ((s:ℝ)/T.card*(1-link s f T i)) +
      chance s M.card T.card 1 * hitCost s M f T i ≤ missSite s f i := by
  rw [← site_zero hi (by omega) ht,← site_one p.order.disjoint hi hs]
  exact p.site_parts rf (by omega) i

#print axioms Frame.mark_part
#print axioms Frame.ordinary_part
end Erdos1020.Slice.Traces
