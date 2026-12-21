import Erdos1020General.MarkOmit

/-! Insertion couples the two exterior layers with a fixed label,
including the singleton layers. Shifting compares a fixed mark with
the mean exterior success rate. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n k r s : ℕ} {M T : Row n} {i j : Fin n} {G : Family n} {H f : Row n → ℝ}

theorem insert_le (o : Pair k r G H) {A B : Row n} (ab : A ⊆ B)
    (sz : B.card = A.card+1) : H A ≤ ind G B := by
  obtain ⟨i,_,hi,rfl⟩ := one_more ab sz
  rcases le_or_gt (H A) 0 with z|z
  · exact z.trans (ind_range G _).1
  simpa only [ind,o.insert z hi,↓reduceIte] using (o.range A).2

theorem increase (o : Pair k r G H) (hr : 1 ≤ s) (ht : s ≤ T.card) :
    avg (layer (s-1) T) H ≤ avg (layer s T) (ind G) := by
  rw [← avg_inc_marginal ht (Nat.sub_le s 1)]
  refine avg_mono fun X hx => ?_
  have h := (mem_powersetCard.mp hx).2
  rw [← avg_const (powersetCard_nonempty.mpr (show s-1 ≤ X.card by omega)) (ind G X)]
  refine avg_mono fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  exact insert_le o sub (by omega)

theorem fixed_increase (o : Pair k r G H) (hs : 2 ≤ s) (ht : s-1 ≤ T.card) (hi : i ∉ T) :
    avg (layer (s-1-1) T) (fun Y => H (insert i Y)) ≤
      avg (layer (s-1) T) (fun X => ind G (insert i X)) := by
  rw [← avg_inc_marginal ht (Nat.sub_le (s-1) 1)]
  refine avg_mono fun X hx => ?_
  obtain ⟨xt,sx⟩ := mem_powersetCard.mp hx
  have ix : i ∉ X := fun h => hi (xt h)
  rw [← avg_const (powersetCard_nonempty.mpr (show s-1-1 ≤ X.card by omega)) (ind G (insert i X))]
  refine avg_mono fun Y hy => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  exact insert_le o (insert_subset_insert i sub) (by
    rw [card_insert_of_notMem ix,card_insert_of_notMem (show i ∉ Y from fun h => ix (sub h))]; omega)

theorem link_increase (o : Pair k r G H) (hs : 2 ≤ s) (ht : s ≤ T.card) (hi : i ∈ T) :
    link (s-1) H T i ≤ link s (ind G) T i :=
  fixed_increase o hs (by rw [card_erase_of_mem hi]; omega) (notMem_erase i T)

theorem last_increase (o : Pair k r G H) (hs : 2 ≤ s) (ht : s ≤ T.card) (hi : i ∉ T) :
    lastCost s i (ind G) T ≤ lastCost (s-1) i H T := by
  have e := fixed_increase o hs (by omega : s-1 ≤ T.card) hi
  unfold lastCost worst
  rw [avg_sub,avg_sub,avg_const (powersetCard_nonempty.mpr (show s-1 ≤ T.card by omega)),
    avg_const (powersetCard_nonempty.mpr (show s-1-1 ≤ T.card by omega))]
  exact sub_le_sub_left e _

theorem single_increase (o : Pair k r G H) (hs : 2 ≤ s) (ht : s ≤ T.card) (off : Disjoint M T) :
    single s M (ind G) T ≤ single (s-1) M H T := by
  rw [single_mean,single_mean]
  unfold failed
  rw [avg_swap,avg_swap (layer (s-1-1) T)]
  exact avg_mono fun i hi => last_increase o hs ht (disjoint_left.mp off hi)

theorem last_ceiling (dec : Decreasing f) (ord : Earlier M T) (hi : i ∈ M)
    (hs : 1 ≤ s) (ht : s ≤ T.card) : lastCost s i f T ≤ 1-avg (layer s T) f := by
  rw [lastCost,← avg_inc_marginal ht (Nat.sub_le s 1),← avg_const
    (powersetCard_nonempty.mpr ht) 1,← avg_sub]
  refine avg_mono fun X hx => ?_
  obtain ⟨xt,sx⟩ := mem_powersetCard.mp hx
  have e : (layer (s-1) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const e (1-f X)]
  refine avg_mono fun Y hy => ?_
  obtain ⟨yx,sy⟩ := mem_powersetCard.mp hy
  obtain ⟨v,hv,vy,rfl⟩ := one_more yx (by omega : X.card = Y.card+1)
  have miss := disjoint_left.mp (ord.disjoint.mono_right xt) hi
  exact sub_le_sub_left (dec.compare (ord i hi v (xt hv)) (fun h => miss (mem_insert_of_mem h)) vy) 1

theorem last_range (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) (i : Fin n) (T : Row n) :
    0 ≤ lastCost s i f T ∧ lastCost s i f T ≤ 1 :=
  avg_range fun _ _ => ⟨sub_nonneg.mpr (rf _).2,sub_le_self _ (rf _).1⟩

theorem single_range (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) (M T : Row n) :
    0 ≤ single s M f T ∧ single s M f T ≤ 1 := by
  rw [single_mean]
  exact avg_range fun X _ => failed_range rf _ _

#print axioms increase
#print axioms link_increase
#print axioms last_increase
#print axioms single_increase
#print axioms last_ceiling
end Erdos1020.Slice.Traces
