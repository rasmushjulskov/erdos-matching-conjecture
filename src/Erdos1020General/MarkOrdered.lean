import Erdos1020General.MarkCovariance
import Erdos1020General.MarkGrams
import Erdos1020General.OppositeOrder

/-! Ordered link means give the three covariance bounds on each
exterior slice and the opposite inequality on singleton marks. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s r : ℕ} {M T : Row n} {f : Row n → ℝ} {i j : Fin n}
  {c g : Fin n → ℝ} {a z : ℝ}

theorem ordered_links (h : Ordered.Left T f) (hs : 1 ≤ s) (ht : s ≤ T.card)
    (hi : i ∈ T) (hj : j ∈ T) (e : i < j) : link s f T j ≤ link s f T i := by
  by_cases b : s=1
  · subst s
    simpa [link,avg,layer] using h i hi j hj e ∅ (empty_subset _) (by simp) (by simp)
  have ij := mem_erase.mpr ⟨e.ne,hi⟩
  have ji := mem_erase.mpr ⟨e.ne',hj⟩
  have t : 1 ≤ s-1 := by omega
  rw [link,link,condition ij t,condition ji t,card_erase_of_mem hj,card_erase_of_mem hi,
    erase_right_comm]
  have same : link (s-1) (fun X => f (insert j X)) (T.erase j) i =
      link (s-1) (fun X => f (insert i X)) (T.erase i) j := by
    rw [link,link,erase_right_comm]
    exact avg_congr fun X _ => by rw [insert_comm]
  rw [same]
  apply add_le_add_right
  have q : 0 < T.card-1 := by omega
  have v : ((s-1:ℕ):ℝ)/((T.card-1:ℕ):ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le_sub_right ht 1)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr v)
  refine avg_mono fun X hx => ?_
  have sub := (mem_powersetCard.mp hx).1
  exact h i hi j hj e X ((sub.trans (erase_subset _ _)).trans (erase_subset _ _))
    (fun m => notMem_erase i T (mem_of_mem_erase (sub m))) (fun m => notMem_erase j _ (sub m))

theorem aligned_of_dec (hc : Antitone c)
    (hg : ∀ i ∈ T, ∀ j ∈ T, i < j → g j ≤ g i) : Aligned T c g := by
  intro i hi j hj
  rcases lt_trichotomy i j with ij|rfl|ji
  · exact Or.inr ⟨hc ij.le,hg _ hi _ hj ij⟩
  · exact Or.inl ⟨le_rfl,le_rfl⟩
  exact Or.inl ⟨hc ji.le,hg _ hj _ hi ji⟩

theorem aligned_links (dec : Decreasing f) (hc : Antitone c) (hs : 1 ≤ s) (ht : s ≤ T.card) :
    Aligned T c (link s f T) :=
  aligned_of_dec hc fun _ hi _ hj ij =>
    ordered_links (fun _ _ _ _ h _ _ => dec.compare h) hs ht hi hj ij

theorem aligned_marked (dec : Decreasing f) (hc : Antitone c) (hd : Disjoint M T)
    (hs : 2 ≤ s) (ht : s ≤ T.card) : Aligned T c (markedLink s M f T) := by
  apply aligned_of_dec hc
  intro i hi j hj ij
  refine avg_mono fun v hv => ordered_links ?_ (by omega) (by omega) hi hj ij
  intro x hx y hy xy X _ missX missY
  have xv : x ≠ v := by rintro rfl; exact disjoint_left.mp hd hv hx
  have yv : y ≠ v := by rintro rfl; exact disjoint_left.mp hd hv hy
  dsimp only
  rw [insert_comm v,insert_comm v]
  exact dec.compare xy (by simp [xv,missX]) (by simp [yv,missY])

theorem mark_cov (dec : Decreasing f) (hc : Antitone c) (hd : Disjoint M T)
    (hm : M.Nonempty) (s : ℕ) :
    avg M (fun i => c i * lastCost s i f T) ≤ avg M c * single s M f T := by
  have e : single s M f T = avg M (fun i => lastCost s i f T) := by
    rw [single_mean]
    exact avg_swap _ _ (fun X i => 1-f (insert i X))
  have al : Aligned M c (fun i => -lastCost s i f T) := by
    apply aligned_of_dec hc
    intro i hi j hj ij
    refine neg_le_neg (avg_mono fun X hx => sub_le_sub_left ?_ 1)
    have off := hd.mono_right (mem_powersetCard.mp hx).1
    exact dec.compare ij (disjoint_left.mp off hi) (disjoint_left.mp off hj)
  have q := al.positive hm
  simp only [pairCov,mul_neg,mean_neg] at q
  rw [e]
  linarith only [q]

theorem link_moments (dec : Decreasing f) (hc : Antitone c) (hd : Disjoint M T)
    (hs : 2 ≤ s) (ht : s ≤ T.card) (lo : ∀ i ∈ T, a ≤ c i) (cap : ∀ i ∈ T, c i ≤ z) :
    OrderedMoments T c (link s f T) a z ∧ OrderedMoments T c (markedLink s M f T) a z := by
  have ne := card_pos.mp (show 0 < T.card by omega)
  exact ⟨(aligned_links dec hc (by omega) ht).moments ne lo cap,
    (aligned_marked dec hc hd hs ht).moments ne lo cap⟩

#print axioms ordered_links
#print axioms mark_cov
#print axioms link_moments
end Erdos1020.Slice.Traces
