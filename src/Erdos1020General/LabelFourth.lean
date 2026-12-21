import Erdos1020General.TailLabels
import EMC.Moments

/-! A fourth moment estimate from the exact inclusion probabilities.
The same bound works on a row and on its uniform one-point deletion. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n j r i : ℕ} {c : Fin n → ℝ} {M : ℝ}

theorem inclusion_step (hn : j < n) (hi : i ≤ j) :
    inclusionProb n j (i+1) = inclusionProb n j i * (((j:ℝ)-i)/(n-i)) := by
  rw [inclusionProb,inclusionProb,Nat.descFactorial_succ,Nat.descFactorial_succ,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_sub (hi.trans hn.le),div_mul_div_comm]
  ring

theorem inclusion_bound (hn : j < n) (hi : i ≤ j) :
    inclusionProb n j (i+1) ≤ inclusionProb n j i * ((j:ℝ)/n) := by
  rw [inclusion_step hn hi]
  have nj : (j:ℝ) < n := by exact_mod_cast hn
  have a : (i:ℝ) ≤ j := by exact_mod_cast hi
  refine mul_le_mul_of_nonneg_left ?_ (by unfold inclusionProb; positivity)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left nj.le (Nat.cast_nonneg (α := ℝ) i)]

theorem fourth_coeff (hj : 3 ≤ j) (hn : 2*j ≤ n) :
    let p := inclusionProb n j
    p 2-2*p 3+p 4 ≤ ((j:ℝ)/n)^2 ∧ p 1-7*p 2+12*p 3-6*p 4 ≤ (j:ℝ)/n := by
  have h : j < n := by omega
  have nz : 0 < n := by omega
  have cap : (j:ℝ)/n ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show 2*(j:ℝ) ≤ n by exact_mod_cast hn]
  have t (i : ℕ) : 0 ≤ inclusionProb n j i := by unfold inclusionProb; positivity
  have a := inclusion_bound h (by omega : 1 ≤ j)
  have b := (inclusion_bound h (by omega : 2 ≤ j)).trans (mul_le_mul_of_nonneg_left cap (t 2))
  have d := (inclusion_bound h hj).trans (mul_le_mul_of_nonneg_left cap (t 3))
  dsimp only
  rw [inclusionProb_one] at a ⊢
  constructor
  · linarith only [a,d,t 3]
  linarith only [b,t 4,t 2]

theorem capped_fourth (hj : 3 ≤ j) (hn : 2*j ≤ n)
    (zero : ∑ i, c i = 0) (cap : ∀ i, |c i| ≤ M) :
    let z := (j:ℝ)/n * ∑ i, c i^2
    mean j (fun X => lin c X ^ 4) ≤ 3*z^2+M^2*z := by
  have room : j ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have t : ∑ i, c i ^ 4 ≤ M^2 * ∑ i, c i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a := pow_le_pow_left₀ (abs_nonneg _) (cap i) 2
    rw [sq_abs] at a
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (c i))]
  have e := fourth_coeff hj hn
  have p := mul_le_mul_of_nonneg_right e.1 (sq_nonneg (∑ i, c i ^ 2))
  have u := mul_le_mul_of_nonneg_right e.2 (by positivity : 0 ≤ ∑ i, c i ^ 4)
  have v := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (j:ℝ)/n)
  dsimp only [mean,space]
  rw [lin_fourth room zero,Fintype.card_fin]
  linarith only [p,u,v]

theorem fourth_rounded (hr : 4 ≤ r) (hn : 2*r ≤ n) (hj : 3 ≤ j) (le : j ≤ r)
    (zero : ∑ i, c i = 0) (cap : ∀ i, |c i| ≤ 209/200)
    (f : inflation n r ≤ 521/500) (v : variance r c ≤ 1/16) :
    mean j (fun X => lin c X ^ 4) ≤ 1343/1000 * variance r c := by
  have lt : r < n := by omega
  have pos : 0 ≤ variance r c :=
    mul_nonneg (kap_pos_nat (by omega) lt).le (by positivity)
  have h : (j:ℝ)/n * (∑ i, c i^2) ≤ 521/500 * variance r c := calc
    _ ≤ (r:ℝ)/n * (∑ i, c i ^ 2) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)) (by positivity)
    _ = inflation n r * variance r c := by rw [variance,← mul_assoc,inflate_kap (by omega) lt]
    _ ≤ _ := mul_le_mul_of_nonneg_right f pos
  have sq := pow_le_pow_left₀ (by positivity) h 2
  refine (capped_fourth hj (by omega) zero cap).trans ?_
  linarith only [sq,h,mul_le_mul_of_nonneg_left v pos,pos]

#print axioms capped_fourth
#print axioms fourth_rounded
end Erdos1020.Slice
