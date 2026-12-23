import Erdos1020General.PeakCoupled

/-! The global and through-label coefficients have the same ordering. Discarding their covariance bounds the energy of the off section. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {S : Row n} {a i j : Fin n} {t : ℕ} {u v : Fin n → ℝ}

theorem scaled_left (p : Frame m r M T) (o : Pair (m+1) r G H) :
    Ordered.Left univ (scaled m r G H) := by
  intro i _ j _ ij X _ hi hj
  have hr := p.hr
  have hm := p.hm
  have t : 1 ≤ r-1 := by omega
  have k : 2 ≤ r := by omega
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (low_pos (by omega : 2 ≤ m+1) k).le)
  refine add_le_add (mul_le_mul_of_nonneg_left
    ((decreasing_ind o.shifted).compare ij hi hj) (up_nonneg hm k))
    (mul_le_mul_of_nonneg_left ?_ (low_pos hm k).le)
  unfold nested
  rw [avg_insert X j hj _ t,avg_insert X i hi _ t]
  apply add_le_add_left
  refine mul_le_mul_of_nonneg_left (avg_mono ?_) (by positivity)
  intro Y hY
  have sub := (mem_powersetCard.mp hY).1
  exact o.dec.compare ij (fun q => hi (sub q)) (fun q => hj (sub q))

theorem plus_order (p : Frame m r M T) (o : Pair (m+1) r G H)
    (hi : i ∈ ground a) (hj : j ∈ ground a) (ij : i ≤ j) :
    plus m r a G H j ≤ plus m r a G H i := by
  rcases ij.eq_or_lt with rfl|e
  · exact le_rfl
  have hr := p.hr
  have h := room p a
  have u : Ordered.Left (ground a) (part a (scaled m r G H)) :=
    (scaled_left p o).insertFirst (subset_univ _) (mem_univ _) (notMem_erase _ _)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (ordered_links u (by omega : 1 ≤ r-1) (by omega) hi hj e) le_rfl)
    (inflation_pos (by omega : 1 ≤ r-1) (by omega : r-1 < (ground a).card)).le

theorem ordered_cov (ht : 1 ≤ t) (h : t < S.card)
    (z : lin u S = 0) (e : Aligned S u v) : 0 ≤ dot (layer t S) (lin u) (lin v) := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  have f := e.positive ne
  have a : avg S u = 0 := by
    change lin u S / (S.card:ℝ) = 0
    rw [z,zero_div]
  rw [pairCov,a,zero_mul,sub_zero,avg] at f
  have p : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
  rw [lin_dot ht h z]
  exact mul_nonneg (kap_pos_nat ht h).le (by simpa using (le_div_iff₀ p).mp f)

theorem same_order (p : Frame m r M T) (o : Pair (m+1) r G H) (a : Fin n) :
    0 ≤ dot (layer (r-1) (ground a)) (lin (free m r a G H)) (lin (plus m r a G H)) := by
  have hr := p.hr
  have h := room p a
  refine ordered_cov (by omega) (by omega) (free_sum p a G H) ?_
  intro i hi j hj
  rcases le_total i j with e|e
  · exact Or.inr ⟨add_le_add_left (p.ordered o e) _,plus_order p o hi hj e⟩
  exact Or.inl ⟨add_le_add_left (p.ordered o e) _,plus_order p o hj hi e⟩

#print axioms plus_order
#print axioms same_order
end Erdos1020.Slice.Traces.Peak
