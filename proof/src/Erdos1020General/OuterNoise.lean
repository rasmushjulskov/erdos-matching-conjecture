import Erdos1020General.OuterSplit

/-! Joint bounds for the norm of the mark error and its change under a random deletion. The positive shift enters only the former. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {l : ℕ} {D : Row l} {U : Fin l → Row n → ℝ} {a : Row n → ℝ}

def netCost (m r : ℕ) (D : Row l) (a : Row n → ℝ) (U : Fin l → Row n → ℝ) :=
  ip r a a + (m:ℝ)^2*avg D (fun i => ip r (U i) (U i))

def factorCost (m r : ℕ) (Q e : ℝ) := (xParam m/(omegaR m r*Q))^2*e

def noise (m r : ℕ) (c Q : ℝ) (a : Row n → ℝ) (U : Fin l → Row n → ℝ) (i : Fin l) :=
  residual r c (xParam m*Q) (blendAt a (U i))

theorem common_cost (h : Shape n m r) (hD : D.Nonempty) (ha : Van univ r 2 a)
    (hu : ∀ X, avg D (fun i => U i X) = 0) (e : ∀ i ∈ D, Van univ r 1 (U i)) :
    (avg D fun i => normK r (r-1) (blendAt a (U i))) ≤
        (xParam m^2/omegaR m r)^2*netCost m r D a U ∧
    (avg D fun i => cut (r-1) (K r univ (blendAt a (U i)))) ≤
        2*((xParam m^2/omegaR m r)^2*netCost m r D a U) := by
  have hr := h.hr
  have hn := h.room
  rw [total_K hD hu,cut_total hD hu (by omega) (by omega),netCost,mul_add,mul_add 2]
  constructor
  · have u := avg_mono (A := D) fun i hi => (pair_mark h (e i hi)).1
    rw [avg_mul_left,avg_mul_left] at u
    exact add_le_add (pair_common h ha).1 u
  have u := avg_mono (A := D) fun i hi => (pair_mark h (e i hi)).2
  rw [avg_mul_left,avg_mul_left,avg_mul_left] at u
  exact add_le_add (pair_common h ha).2 u

theorem noise_bound (h : Shape n m r) (hD : D.Nonempty) (ha : Van univ r 2 a)
    (hu : ∀ X, avg D (fun i => U i X) = 0) (e : ∀ i ∈ D, Van univ r 1 (U i)) (c Q : ℝ) :
    (avg D fun i => ip (r-1) (noise m r c Q a U i) (noise m r c Q a U i)) ≤
        c^2+factorCost m r Q (netCost m r D a U) ∧
    (avg D fun i => cut (r-1) (noise m r c Q a U i)) ≤
        2*factorCost m r Q (netCost m r D a U) := by
  have hr := h.hr
  have hn := h.room
  have u := common_cost h hD ha hu e
  have s (i) (hi : i ∈ D) :
      ip (r-1) (noise m r c Q a U i) (noise m r c Q a U i) =
      c^2+normK r (r-1) (blendAt a (U i))/(xParam m*Q)^2 := by
    refine norm_residual (by omega) _ _ _ ?_
    rw [mean]
    unfold blendAt
    rw [avg_add,ha.mean (by decide),(e i hi).mean (by decide),zero_add]
  have z (v : ℝ) : (xParam m^2/omegaR m r)^2*v/(xParam m*Q)^2 = factorCost m r Q v := by
    have x := x_pos h.hm
    rw [factorCost,div_pow,div_pow,mul_pow,mul_pow]
    field_simp
  rw [avg_congr s,avg_add,avg_const hD,price_div,← z]
  refine ⟨add_le_add le_rfl (div_le_div_of_nonneg_right u.1 (sq_nonneg _)),?_⟩
  simp only [noise,cut_residual (by omega : 1 ≤ r-1) (by omega : r-1 ≤ n),price_div]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right u.2 (sq_nonneg _)

#print axioms common_cost
#print axioms noise_bound
end Erdos1020.Slice.Traces.Outer
