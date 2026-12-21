import Erdos1020General.MarkTriple

/-! A covariance and its square-coordinate counterpart. The three
sample inequality gives a sharper bound than the pairwise slope test. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {α : Type*} {S : Finset α} {c g : α → ℝ} {a z : ℝ}

def pairCov (S : Finset α) (c g : α → ℝ) :=
  avg S (fun i => c i * g i) - avg S c * avg S g

theorem pair_double (ne : S.Nonempty) (c g : α → ℝ) :
    avg S (fun i => avg S (fun j => (c j-c i)*(g j-g i))) = 2*pairCov S c g := by
  simp only [pairCov,sub_mul,mul_sub,avg_sub,avg_mul_left,avg_mul_right,avg_const ne]
  ring

theorem Aligned.positive (al : Aligned S c g) (ne : S.Nonempty) : 0 ≤ pairCov S c g := by
  have t : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ (c j-c i)*(g j-g i) := by
    intro i hi j hj
    rcases al i hi j hj with h|h
    · exact mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.1) (sub_nonpos.mpr h.2)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  rw [← pair_double ne]
  exact div_nonneg (sum_nonneg fun i hi => div_nonneg (sum_nonneg (t i hi))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem Aligned.upper (al : Aligned S c g) (ne : S.Nonempty) (cap : ∀ i ∈ S, c i ≤ z) :
    pairCov S (fun i => c i^2) g ≤ (z+avg S c)*pairCov S c g := by
  let f i := (z+avg S c)*c i - c i^2
  let W i j k := wedge z (c i) (c j) (c k) (g i) (g j)
  have h : 0 ≤ tripleMean S W := triple_pos (al.cycle cap)
  have e (i j) : avg S (W i j) = (f j-f i)*(g j-g i) := by
    unfold W f wedge
    simp only [avg_mul_left,avg_sub,avg_add,avg_const ne]
    ring
  simp_rw [tripleMean,e,pair_double ne] at h
  simp only [pairCov,f,sub_mul,mul_assoc,avg_sub,avg_mul_left] at h
  unfold pairCov
  linarith only [h]

theorem Aligned.reflect (al : Aligned S c g) :
    Aligned S (fun i => -c i) (fun i => -g i) := by
  intro i hi j hj
  rcases al i hi j hj with h|h
  · exact Or.inr ⟨neg_le_neg h.1,neg_le_neg h.2⟩
  exact Or.inl ⟨neg_le_neg h.1,neg_le_neg h.2⟩

theorem mean_neg (S : Finset α) (c : α → ℝ) :
    avg S (fun i => -c i) = -avg S c := by rw [avg,avg,sum_neg_distrib,neg_div]

theorem Aligned.lower (al : Aligned S c g) (ne : S.Nonempty) (lo : ∀ i ∈ S, a ≤ c i) :
    (a+avg S c)*pairCov S c g ≤ pairCov S (fun i => c i^2) g := by
  have t := al.reflect.upper ne (fun i hi => neg_le_neg (lo i hi))
  simp only [pairCov,neg_sq,neg_mul,mul_neg,neg_neg,mean_neg] at t
  unfold pairCov
  linarith only [t]

def OrderedMoments (S : Finset α) (c g : α → ℝ) (a z : ℝ) :=
  0 ≤ pairCov S c g ∧
  (a+avg S c)*pairCov S c g ≤ pairCov S (fun i => c i^2) g ∧
  pairCov S (fun i => c i^2) g ≤ (z+avg S c)*pairCov S c g

theorem Aligned.moments (al : Aligned S c g) (ne : S.Nonempty) (lo : ∀ i ∈ S, a ≤ c i)
    (cap : ∀ i ∈ S, c i ≤ z) : OrderedMoments S c g a z :=
  ⟨al.positive ne,al.lower ne lo,al.upper ne cap⟩

#print axioms Aligned.positive
#print axioms Aligned.upper
#print axioms Aligned.lower
#print axioms Aligned.moments
end Erdos1020.Slice.Traces
