import Erdos1020General.WeightProduct

/-! A telescoping bound on a binomial tail proves b ≥ 1/3 without
using real analysis. The same product estimate gives D ≥ 1/4. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r i : ℕ}

def term (r : ℕ) (z : ℝ) (i : ℕ) := z^i * (r.choose i : ℝ)

theorem term_sum (r : ℕ) (z : ℝ) :
    (1+z)^r = ∑ i ∈ range (r+1), term r z i := by
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one,term]

theorem term_step (r : ℕ) (z : ℝ) (hi : i ≤ r) :
    ((i:ℝ)+1) * term r z (i+1) = ((r:ℝ)-i) * z * term r z i := by
  have recur := congrArg (fun q : ℕ => (q:ℝ)) (Nat.choose_succ_right_eq r i)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi] at recur
  unfold term
  rw [pow_succ]
  linear_combination z^(i+1) * recur

theorem term_pos {z : ℝ} (hz : 0 ≤ z) (r i : ℕ) : 0 ≤ term r z i := by
  unfold term
  positivity

theorem telescope (hr : 2 ≤ r) {j : ℕ} (hj : 2 ≤ j) (ub : j ≤ r+1) :
    let z := 1/((r:ℝ)-1)
    r * (∑ i ∈ range j, term r z i) + 2*((r:ℝ)-1) * term r z j ≤ r*(3+z) := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  have p : 0 < (r:ℝ)-1 := by linarith
  let z := 1/((r:ℝ)-1)
  have hz : 0 ≤ z := (one_div_pos.mpr p).le
  induction j, hj using Nat.le_induction with
  | base =>
    have e := term_step r z (by omega : 1 ≤ r)
    norm_num [term] at e
    norm_num [sum_range_succ,term]
    unfold z at e
    field_simp at e ⊢
    linarith only [e]
  | succ j hj ih =>
    have a := term_step r z (by omega : j ≤ r)
    have lower : (2:ℝ) ≤ j := by exact_mod_cast hj
    have le : 2 * term r z (j+1) ≤ ((r:ℝ)-2)*z*term r z j :=
      calc
        _ ≤ ((j:ℝ)+1) * term r z (j+1) :=
          mul_le_mul_of_nonneg_right (by linarith) (term_pos hz _ _)
        _ = _ := a
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hz) (term_pos hz _ _)
    have step := mul_le_mul_of_nonneg_left le p.le
    rw [← mul_assoc _ (_ * z),← mul_assoc _ _ z, mul_right_comm _ _ z,
      show ((r:ℝ)-1)*z=1 from mul_one_div_cancel p.ne'] at step
    change (r:ℝ) * (∑ i ∈ range (j+1), term r z i) +
      2*((r:ℝ)-1) * term r z (j+1) ≤ r*(3+z)
    rw [sum_range_succ]
    linarith only [step,ih (by omega)]

theorem binomial_upper (hr : 2 ≤ r) :
    (1+1/((r:ℝ)-1))^r ≤ 3+1/((r:ℝ)-1) := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have a := telescope hr (show 2 ≤ r+1 by omega) le_rfl
  rw [term_sum]
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_right
    (mul_nonneg (by positivity) (term_pos (one_div_pos.mpr p).le r (r+1)))).trans a) (by positivity)

theorem inv_D_upper (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/failure (m+1) r ≤ 3+1/((r:ℝ)-1) := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [by_rank hm hr]
  refine le_trans ?_ (binomial_upper hr)
  rw [← card_range r]
  rw [← prod_const]
  simp only [card_range]
  refine prod_le_prod₀ (fun i _ => by unfold ratio; positivity) (fun i _ => ?_)
  have den : 0 < (m:ℝ)*((r:ℝ)-1)+i := by positivity
  rw [ratio,div_le_iff₀ den]
  field_simp
  linarith only [Nat.cast_nonneg (α := ℝ) i]

theorem third (hk : 2 ≤ m) (hr : 2 ≤ r) : 1/3 ≤ lowWeight m r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have h := inv_D_upper (by omega : 1 ≤ k) hr
  have a : 1/lowWeight (k+1) r ≤ 3 := by rw [inv_b hk hr]; linarith
  rw [div_le_iff₀ (low_pos hk hr)] at a
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
  linarith

#print axioms binomial_upper
#print axioms third
end Erdos1020.Slice.Weights
