import Erdos1020General.NodeMove

/-! Uniform bounds on the slope, cubic coefficient and the signed slope error. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

theorem beta_max (n : ℕ) (h : 0 ≤ z) : p.beta n z ≤ p.beta n 0 := by
  have t := p.right (le_refl (0:ℝ))
  have g := add_le_add_left h p.C
  have k : p.kr n z ≤ p.kr n 0 := by
    simpa only [one_mul,kr] using ((((Major.unit p).more t g).more t g).sum n)
  rw [p.beta_eq n h,p.beta_eq n (le_refl (0:ℝ)),theta_zero,zero_add,mul_add,mul_add p.d]
  exact add_le_add k (add_le_add (p.both_weight n h) (p.R_weight n h))

theorem pair_double (n : ℕ) (h : 0 ≤ z) :
    (z+p.C+p.a)*((p.theta z+p.d)*p.twicePair n z) ≤
      (0+p.C+p.a)*(p.d*p.twicePair n 0) := by
  have t := (p.pair_major h).more (p.left le_rfl) (sub_le_sub_right h p.d)
  have f := (t.more (p.right le_rfl) (add_le_add_left h p.C)).sum n
  rw [← p.flip_pair n h,← p.flip_pair n (le_refl (0:ℝ)),mul_assoc,mul_assoc (0-p.d+p.a)] at f
  have a := p.scale_left z f
  linarith only [a]

theorem T_shift (n : ℕ) (h : 0 ≤ z) :
    (z+p.C+p.a)*p.T n z ≤ (p.a+p.C)*p.T n 0 := by
  have t := (p.right_major h).more (p.right le_rfl) (add_le_add_left h p.C)
  have f : (z+p.C+p.a)*p.R n z ≤ (0+p.C+p.a)*p.R n 0 :=
    (t.more (p.left le_rfl) (sub_le_sub_right h p.d)).sum n
  have q := p.pair_double n h
  change _ ≤ (p.a+p.C)*(p.R n 0+(p.theta 0+p.d)*p.twicePair n 0)
  rw [theta_zero,zero_add,show p.T n z = p.R n z+(p.theta z+p.d)*p.twicePair n z from rfl]
  linarith only [f,q]

theorem zT (n : ℕ) (h : 0 ≤ z) : z*p.T n z ≤ (p.a+p.C)*p.T n 0 := by
  have t : z ≤ z+p.C+p.a := by linarith only [p.cp,p.ap]
  exact (mul_le_mul_of_nonneg_right t (p.Tpos n h).le).trans (p.T_shift n h)

theorem T_max (n : ℕ) (h : 0 ≤ z) : p.T n z ≤ p.T n 0 := by
  apply le_of_mul_le_mul_left _ (add_pos p.ap p.cp)
  have t : p.a+p.C ≤ z+p.C+p.a := by linarith only [h]
  exact (mul_le_mul_of_nonneg_right t (p.Tpos n h).le).trans (p.T_shift n h)

theorem left_error (n : ℕ) (h : 0 ≤ z) :
    -p.d*p.T n 0 ≤ p.A n z-p.beta n z := by
  rw [p.beta_diff n h]
  have e : p.T n z = p.R n z+(p.theta z+p.d)*p.twicePair n z := rfl
  have t : p.T n 0 = p.R n 0+p.d*p.twicePair n 0 := by
    rw [T,theta_zero,zero_add]; rfl
  rw [e,t]
  linarith only [mul_le_mul_of_nonneg_left (p.pair_weight n h) p.dp.le,
    p.R_weight n h,mul_nonneg p.cp.le (p.Rpos n h).le]

theorem right_error (n : ℕ) (h : 0 ≤ z) :
    p.A n z-p.beta n z ≤ max p.κ 0*p.T n 0 := by
  rw [p.beta_diff n h]
  have f := mul_le_mul_of_nonneg_left (p.T_ge n h) p.cp.le
  have k := mul_le_mul (le_max_left p.κ 0) (p.T_max n h) (p.Tpos n h).le (le_max_right _ _)
  rw [κ] at k ⊢
  linarith only [f,k,mul_nonneg (p.th h) (p.Rpos n h).le]

end Data

#print axioms Data.beta_max
#print axioms Data.zT
#print axioms Data.T_max
#print axioms Data.left_error
#print axioms Data.right_error
end Erdos1020.Slice.Traces.Peak.Nodes
