import Erdos1020General.OuterCutLaw

/-! Orthogonality between the common part and the centred deviations survives either disjoint averaging operator. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {l t : ℕ} {D : Row l} {U : Fin l → Row n → ℝ} {a : Row n → ℝ}

def blendAt (a b : Row n → ℝ) (X : Row n) := a X + b X

def normK (r t : ℕ) (f : Row n → ℝ) :=
  ip t (K r univ f) (K r univ f)

theorem K_average (hu : ∀ X, avg D (fun i => U i X) = 0) (r : ℕ) (X : Row n) :
    avg D (fun i => K r univ (U i) X) = 0 := by
  unfold K
  rw [avg_swap]
  simp only [hu]
  simp [avg]

theorem total_K (hD : D.Nonempty) (hu : ∀ X, avg D (fun i => U i X) = 0)
    (r t : ℕ) (a : Row n → ℝ) :
    (avg D fun i => normK r t (blendAt a (U i))) = normK r t a+avg D (fun i => normK r t (U i)) := by
  unfold normK ip dot
  rw [avg_swap D,avg_swap D,← avg_add]
  refine avg_congr fun X _ => ?_
  have e (i : Fin l) : K r univ (blendAt a (U i)) X = K r univ a X + K r univ (U i) X :=
    avg_add _ a (U i)
  simp only [e,← sq,add_sq,avg_add,avg_const hD,avg_mul_left,K_average hu,mul_zero,add_zero]

theorem cut_total (hD : D.Nonempty) (hu : ∀ X, avg D (fun i => U i X) = 0)
    (ht : 1 ≤ t) (room : r+t ≤ n) (a : Row n → ℝ) :
    (avg D fun i => cut t (K r univ (blendAt a (U i)))) =
      cut t (K r univ a)+avg D (fun i => cut t (K r univ (U i))) := by
  have e := total_K hD hu r t a
  have v := total_K hD hu r (t-1) a
  unfold normK at e v
  simp only [cut_K ht room,avg_mul_left,avg_sub,e,v]
  ring

theorem pair_common (h : Shape n m r) (ha : Van univ r 2 a) :
    normK r (r-1) a ≤ (xParam m ^ 2/omegaR m r)^2*ip r a a ∧
    cut (r-1) (K r univ a) ≤ 2*((xParam m ^ 2/omegaR m r)^2*ip r a a) := by
  have hn := h.room
  have hr := h.hr
  have l := cut_pair (by omega : 1 ≤ r-1) hn (Nat.sub_le _ _) h.small (by decide)
    (by decide) ha
  have u : Slice.factor n r (r-1) 2 ≤ (xParam m ^ 2/omegaR m r)^2 := by
    rw [← h.factor_one,sq]
    exact factor_falls (by omega) 1
  have e := mul_le_mul_of_nonneg_right u (nonneg (space r (Fin n)) a)
  rw [cut_K (by omega) (by omega)]
  exact ⟨l.1.trans e,l.2.trans (mul_le_mul_of_nonneg_left e (by norm_num))⟩

theorem pair_mark (h : Shape n m r) (ha : Van univ r 1 a) :
    normK r (r-1) a ≤ (xParam m ^ 2/omegaR m r)^2*((m:ℝ)^2*ip r a a) ∧
    cut (r-1) (K r univ a) ≤ 2*((xParam m ^ 2/omegaR m r)^2*((m:ℝ)^2*ip r a a)) := by
  have hn := h.room
  have hr := h.hr
  have hm := h.hm
  have hp := h.pos
  have l := cut_pair (by omega : 1 ≤ r-1) hn (Nat.sub_le _ _) h.small (by decide)
    (by decide) ha
  have u : Slice.factor n r (r-1) 1 ≤ (xParam m ^ 2/omegaR m r)^2*(m:ℝ)^2 := by
    rw [h.factor_one,xParam]
    field_simp
    exact h.high
  have e := mul_le_mul_of_nonneg_right u (nonneg (space r (Fin n)) a)
  rw [mul_assoc _ ((m:ℝ)^2)] at e
  rw [cut_K (by omega) (by omega)]
  exact ⟨l.1.trans e,l.2.trans (mul_le_mul_of_nonneg_left e (by norm_num))⟩

#print axioms K_average
#print axioms total_K
#print axioms cut_total
#print axioms pair_common
#print axioms pair_mark
end Erdos1020.Slice.Traces.Outer
