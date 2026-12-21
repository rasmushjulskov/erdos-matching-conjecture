import Erdos1020General.TailClose

/-! A fourth moment bound with the exact variance normalization. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Exterior
variable {n r : ℕ} {u : Fin n → ℝ} {M : ℝ}

theorem quad_coeff {p j : ℝ} (hj : 3 ≤ j) (hn : 5*j ≤ p) :
    j/p*((j-1)/(p-1))*((p-j)/(p-2))*((p-j-1)/(p-3)) ≤ kap p j ^ 2 := by
  have a : 0 < p := by linarith
  have b : 0 < p-1 := by linarith
  have c : 0 < p-2 := by linarith
  have d : 0 < p-3 := by linarith
  have e : 0 < p-j := by linarith
  have up : (j-1)*p*(p-1) ≤ j*(p-2)*(p-3) := by
    linarith only [mul_nonneg a.le (show 0 ≤ p-4*j-1 by linarith),hj]
  have z : (j-1)*p*(p-1)*(p-j-1) ≤ j*(p-2)*(p-3)*(p-j) := by
    apply mul_le_mul up (by linarith) (by linarith) (by positivity)
  have f : 0 < j := by linarith
  rw [kap]
  field_simp
  linarith only [z]

theorem inclusion_cap (hr : 3 ≤ r) (hn : 5*r ≤ n) :
    let p := inclusionProb n r
    p 2-2*p 3+p 4 ≤ kap n r ^ 2 ∧ p 1-7*p 2+12*p 3-6*p 4 ≤ kap n r := by
  have h : r < n := by omega
  have hj : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hl : 5*(r:ℝ) ≤ n := by exact_mod_cast hn
  have nz : 0 < (n:ℝ) := by linarith
  have a : 0 < (n:ℝ)-1 := by linarith
  have b : 0 < (n:ℝ)-2 := by linarith
  have c : 0 < (n:ℝ)-3 := by linarith
  have two : inclusionProb n r 2 = (r:ℝ)/n*((r-1)/(n-1)) := by
    simpa [inclusionProb_one] using inclusion_step h (show 1 ≤ r by omega)
  have s : inclusionProb n r 1 - inclusionProb n r 2 = kap n r := by
    rw [inclusionProb_one,two,kap]
    field_simp
    ring
  dsimp only
  constructor
  · have e : inclusionProb n r 2-2*inclusionProb n r 3+inclusionProb n r 4 =
        (r:ℝ)/n*((r-1)/(n-1))*((n-r)/(n-2))*((n-r-1)/(n-3)) := by
      rw [inclusion_step h hr,inclusion_step h (by omega : 2 ≤ r),two]
      norm_num
      field_simp
      ring
    rw [e]
    exact quad_coeff hj hl
  have a2 : 0 ≤ inclusionProb n r 2 := by unfold inclusionProb; positivity
  have a4 : 0 ≤ inclusionProb n r 4 := by unfold inclusionProb; positivity
  have cap : (r:ℝ)/n ≤ 1/2 := (div_le_iff₀ nz).mpr (by linarith)
  have u := (inclusion_bound h (by omega : 2 ≤ r)).trans (mul_le_mul_of_nonneg_left cap a2)
  linarith only [u,a4,s]

theorem sharp_fourth (hr : 3 ≤ r) (hn : 5*r ≤ n)
    (zero : ∑ i, u i = 0) (cap : ∀ i, |u i| ≤ M) :
    mean r (fun X => lin u X ^ 4) ≤ 3*(variance r u)^2 + M^2*variance r u := by
  have room : r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have t : ∑ i, u i ^ 4 ≤ M^2 * ∑ i, u i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a := pow_le_pow_left₀ (abs_nonneg _) (cap i) 2
    rw [sq_abs] at a
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (u i))]
  have e := inclusion_cap hr hn
  have p := mul_le_mul_of_nonneg_right e.1 (sq_nonneg (∑ i, u i ^ 2))
  have z := mul_le_mul_of_nonneg_right e.2 (by positivity : 0 ≤ ∑ i, u i ^ 4)
  have v := mul_le_mul_of_nonneg_left t (kap_pos_nat (by omega : 0 < r) (by omega : r < n)).le
  unfold mean space variance
  rw [lin_fourth room zero,Fintype.card_fin]
  linarith only [p,z,v]

#print axioms inclusion_cap
#print axioms sharp_fourth
end Erdos1020.Slice.Exterior
