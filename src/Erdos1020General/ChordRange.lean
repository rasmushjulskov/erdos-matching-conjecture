import Erdos1020General.ChordEquations

/-! Probability ranges and covariance bounds on a finite layer. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {α : Type*} {n k r : ℕ} {G : Family n} {H f : Row n → ℝ}

def Probability (r : ℕ) (f : Row n → ℝ) :=
  ∀ X ∈ space r (Fin n), 0 ≤ f X ∧ f X ≤ 1

def gapField (r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  ind G X - nested (r-1) H X

def liftFactor (n r : ℕ) :=
  (((r-1:ℕ):ℝ)/r) * (((n-r:ℕ):ℝ)/(n-(r-1):ℕ))

theorem ind_range (G : Family n) (X : Row n) : 0 ≤ ind G X ∧ ind G X ≤ 1 := by
  unfold ind
  split <;> norm_num

theorem avg_range {S : Finset α} {q : α → ℝ}
    (h : ∀ X ∈ S, 0 ≤ q X ∧ q X ≤ 1) : 0 ≤ avg S q ∧ avg S q ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg fun X hx => (h X hx).1) (Nat.cast_nonneg _),?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [avg]
  exact (avg_mono fun X hx => (h X hx).2).trans_eq (avg_const hs _)

theorem score_range {g h : ℝ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (a : 0 ≤ g ∧ g ≤ 1) (b : 0 ≤ h ∧ h ≤ 1) :
    0 ≤ Score k r g h ∧ Score k r g h ≤ 1 := by
  have u := up_nonneg hk hr
  have l := (low_pos hk hr).le
  exact ⟨add_nonneg (mul_nonneg u a.1) (mul_nonneg l b.1),
    (add_le_add (mul_le_of_le_one_right u a.2) (mul_le_of_le_one_right l b.2)).trans_eq
      (weight_sum k r)⟩

theorem Pair.lift (p : Pair k r G H) (hr : 1 ≤ r) {X : Row n} (hx : X ∈ space r (Fin n)) :
    0 ≤ nested (r-1) H X ∧ nested (r-1) H X ≤ ind G X := by
  have size := (mem_powersetCard.mp hx).2
  have pos := avg_range (S := layer (r-1) X) (fun Y _ => p.range Y)
  refine ⟨pos.1,?_⟩
  by_cases g : X ∈ G
  · rw [ind,ite_eq_left g]
    exact pos.2
  have room : r-1 ≤ X.card := by omega
  rw [ind,ite_eq_right g,nested,← avg_const (powersetCard_nonempty.mpr room) 0]
  refine avg_mono fun Y hy => le_of_not_gt fun h => ?_
  have sub := (mem_powersetCard.mp hy).1
  have complete : Twin.Completes G (Positives H) :=
    fun _ e i hi => p.insert (mem_filter.mp e).2 hi
  exact g (completes_superset complete (mem_filter.mpr ⟨mem_univ _,h⟩) sub
    (by rw [size,(mem_powersetCard.mp hy).2]; omega))

theorem Pair.gap_prob (p : Pair k r G H) (hr : 1 ≤ r) : Probability r (gapField r G H) := by
  intro X hx
  have h := p.lift hr hx
  exact ⟨sub_nonneg.mpr h.2,(sub_le_self _ h.1).trans (ind_range G X).2⟩

theorem Pair.blend_prob (p : Pair k r G H) (hr : 2 ≤ r) (s : ℕ) (hs : 2 ≤ s) :
    Probability r (upperTest s r G H) := by
  intro X _
  exact score_range hs hr (ind_range G X) (avg_range fun Y _ => p.range Y)

theorem Probability.mean_range (p : Probability r f) : 0 ≤ mean r f ∧ mean r f ≤ 1 := avg_range p

theorem Probability.variance_bound (p : Probability r f) :
    cov r f f ≤ mean r f * (1-mean r f) := by
  have e : ip r f f ≤ mean r f := avg_mono fun X hx =>
    mul_le_of_le_one_right (p X hx).1 (p X hx).2
  unfold cov
  linarith only [e]

theorem Probability.quarter (p : Probability r f) : cov r f f ≤ 1/4 :=
  p.variance_bound.trans (by nlinarith only [sq_nonneg (mean r f - 1/2)])

theorem gap_mean (hn : r ≤ n) (G : Family n) (H : Row n → ℝ) :
    mean r (gapField r G H) = excess r G H := by
  unfold gapField excess
  rw [← lower_identity hn H]
  exact avg_sub _ _ _

theorem test_mean (hn : r ≤ n) (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    mean r (upperTest k r G H) = Score k r (mean r (ind G)) (mean (r-1) H) := by
  rw [← lower_identity hn H]
  unfold upperTest blend mean Score
  rw [avg_add,avg_mul_left,avg_mul_left]

#print axioms Pair.lift
#print axioms Probability.quarter
end Erdos1020.Slice
