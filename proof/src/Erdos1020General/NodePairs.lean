import Erdos1020General.NodeScales
import Erdos1020General.NodeArrange

/-! Evaluate all mixed differences at the two nodes, with strict positivity and the identity for the slope error. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

def both (n : ℕ) (z : ℝ) := p.dd n [z-p.d,z-p.d,z+p.C]
def twicePair (n : ℕ) (z : ℝ) := p.dd n [z-p.d,z-p.d,z+p.C,z+p.C]

theorem width (z : ℝ) : z+p.C-(z-p.d) = p.B := by rw [B]; ring

theorem slope (n : ℕ) (h : 0 ≤ z) :
    p.B*p.Q n z = p.phi n (z-p.d)-p.phi n (z+p.C) := by
  rw [← p.width z]
  exact p.diff_dd n (p.left h) (p.right h) []
theorem jump_l (n : ℕ) (h : 0 ≤ z) : p.B*p.both n z = p.kl n z-p.Q n z := by
  rw [← p.width z]
  exact p.difference n [z-p.d] [] (p.left h) (p.right h) (by simp [p.left h])
theorem jump_r (n : ℕ) (h : 0 ≤ z) : p.B*p.R n z = p.Q n z-p.kr n z := by
  rw [← p.width z]
  exact p.diff_dd n (p.left h) (p.right h) [z+p.C]
theorem jump_lr (n : ℕ) (h : 0 ≤ z) :
    p.B*p.twicePair n z = p.both n z-p.R n z := by
  rw [← p.width z]
  exact p.difference n [z-p.d] [z+p.C] (p.left h) (p.right h) (by simp [p.left h,p.right h])

theorem beta_eq (n : ℕ) (h : 0 ≤ z) :
    p.beta n z = p.kr n z+(p.theta z+p.d)*(p.both n z+p.R n z) := by
  have t : (p.kl n z-p.kr n z)/p.B = p.both n z+p.R n z := by
    rw [div_eq_iff p.bp.ne']
    linarith only [p.jump_l n h,p.jump_r n h]
  rw [beta,t]

theorem beta_diff (n : ℕ) (h : 0 ≤ z) :
    p.A n z-p.beta n z = (p.C-p.theta z)*p.R n z-p.d*p.T n z := by
  have t := p.jump_r n h
  rw [B] at t
  rw [p.beta_eq n h,A,L]
  unfold both
  linarith only [t]

theorem beta_zero (n : ℕ) : p.beta n 0 = (p.d*p.kl n 0+p.C*p.kr n 0)/p.B := by
  have f := p.bp
  rw [beta,theta_zero]
  field_simp
  rw [B]
  ring

theorem Rpos (n : ℕ) (h : 0 ≤ z) : 0 < p.R n z :=
  p.dd_pos _ (by simp [p.left h,p.right h])
theorem T_ge (n : ℕ) (h : 0 ≤ z) : p.R n z ≤ p.T n z :=
  le_add_of_nonneg_right (mul_nonneg (add_nonneg (p.th h) p.dp.le)
    (p.dd_pos _ (by simp [p.left h,p.right h])).le)
theorem Tpos (n : ℕ) (h : 0 ≤ z) : 0 < p.T n z := (p.Rpos n h).trans_le (p.T_ge n h)
theorem beta_pos (n : ℕ) (h : 0 ≤ z) : 0 < p.beta n z := by
  rw [p.beta_eq n h]
  exact add_pos (p.dd_pos _ (by simp [p.right h])) (mul_pos
    (add_pos_of_nonneg_of_pos (p.th h) p.dp)
      (add_pos (p.dd_pos _ (by simp [p.left h,p.right h])) (p.Rpos n h)))

end Data

#print axioms Data.beta_eq
#print axioms Data.beta_diff
#print axioms Data.beta_zero
#print axioms Data.Tpos
end Erdos1020.Slice.Traces.Peak.Nodes
