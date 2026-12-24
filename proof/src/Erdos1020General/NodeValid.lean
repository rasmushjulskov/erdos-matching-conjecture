import Erdos1020General.NodeSquare

/-! Finish the two-node price with an exact linear error term. No bound on the unperturbed argument is needed. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Data
variable (p : Data) {i j k n : ℕ} {a b c d e x y z u v w : ℝ} {xs ys : List ℝ}

private theorem complete {J D P w : ℝ} (h : 0 < J) :
    0 ≤ J*D^2+P*D*w+P^2/(4*J)*w^2 := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*J by positivity)
  have f : 4*J*(P^2/(4*J)*w^2) = P^2*w^2 := by
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  rw [mul_add,f]
  linarith only [sq_nonneg (2*J*D+P*w)]

theorem stability (n : ℕ) {q γ : ℝ} (h : 0 ≤ z) (e : 0 ≤ z+q)
    (cl : |c| ≤ b) (v : 0 ≤ u) (g : 0 ≤ γ) (cut : q ≤ u+γ*z) :
    p.H n z c+p.line n z c*(q-c)-p.K n b u γ*(q-c)^2 ≤ (p.theta z-c)*p.phi n (z+q) := by
  have t := mul_le_mul_of_nonneg_right (p.bounded n h e cl v g cut) (sq_nonneg (q-c))
  have s := complete (D := p.D q) (P := p.P n z q-3*p.T n z) (w := q-c) (p.jp' n h e)
  unfold charge at t
  linarith only [t,s,p.error_id n h e c]

theorem valid (n : ℕ) : p.Valid n := by
  intro z h
  exact ⟨p.constant n h,(p.beta_pos n h).le,p.beta_max n h,
    (p.Tpos n h).le,p.T_max n h,p.zT n h,p.left_error n h,p.right_error n h,
    fun e cl v g cut => p.stability n h e cl v g cut⟩

end Data

#print axioms Data.stability
#print axioms Data.valid
end Erdos1020.Slice.Traces.Peak.Nodes
