import Erdos1020General.RankCutline

/-! The affine lower guarantee with a moving threshold. A single price handles the full variance interval. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Curve
variable {a b c g h k l p q s t u v w x y z C M₀ H₀ : ℝ}

structure Choice (C H₀ M₀ g z a k p q : ℝ) : Prop where
  d : Caps C H₀ M₀ g
  a0 : 0 ≤ a
  az : a ≤ z
  z1 : z ≤ C+H₀*z
  k0 : 0 ≤ k
  kp : k ≤ a*p
  small : k ≤ 0 ∨ k+M₀*q ≤ 1

def payment (P L : ℝ → ℝ) (z l w v : ℝ) :=
  w*P w+(v+(1-l)*w^2)*L (max z w)

variable {P L : ℝ → ℝ}

theorem can_pay (f : Polygon C H₀ M₀ g z p q P L) (u : z ≤ w) (g1 : g ≤ 1-l) :
    1 ≤ payment P L z l w M₀ := by
  have t := mul_le_mul_of_nonneg_right g1 (sq_nonneg w)
  rw [payment,max_eq_right u]
  exact (f.pay _ u).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl t) (f.bounds w u).1))

namespace Choice
variable (d : Choice C H₀ M₀ g z a k p q) (f : Polygon C H₀ M₀ g z p q P L)
include d f

theorem upper (u : z ≤ w) (g1 : g ≤ 1-l) (l1 : l ≤ 1) (v0 : 0 ≤ v) (vm : v ≤ M₀) :
    line k 1 (v/M₀) ≤ payment P L z l w v := by
  have w0 := d.a0.trans (d.az.trans u)
  have e := can_pay f u g1
  have s : k ≤ payment P L z l w 0 := by
    rcases d.small with h|h
    · exact h.trans (add_nonneg (mul_nonneg w0 (f.pos _))
        (mul_nonneg (add_nonneg le_rfl (mul_nonneg (sub_nonneg.mpr l1)
          (sq_nonneg _))) (f.range w).1))
    have y := mul_le_mul_of_nonneg_left (f.range w).2 d.d.m.le
    unfold payment at e ⊢
    linarith only [e,h,y]
  have r := div_nonneg v0 d.d.m.le
  have t := sub_nonneg.mpr ((div_le_one d.d.m).mpr vm)
  have x := mul_le_mul_of_nonneg_left e r
  have y := mul_le_mul_of_nonneg_left s t
  have h := mul_div_cancel₀ v d.d.m.ne'
  have s' : M₀*(v/M₀)*L (max z w) = v*L (max z w) := congrArg (· * L (max z w)) h
  unfold line
  unfold payment at x y ⊢
  linarith only [x,y,s']

theorem low (wz : w ≤ z) : payment P L z l w v = below p q z l w v := by
  rw [payment,max_eq_left wz,f.slope,f.line w (wz.trans d.z1),below]
  ring

theorem guarantee (w0 : 0 ≤ w) (l0 : 0 ≤ l) (l1 : l ≤ 1) (g1 : g ≤ 1-l)
    (v0 : 0 ≤ v) (vm : v ≤ M₀) :
    line k 1 (v/M₀) ≤ payment P L z l w v+(p+z*q)*max 0 (line a z (v/M₀)-w) := by
  rcases le_total z w with u|u
  · have s := add_nonneg f.pn (mul_nonneg (d.a0.trans d.az) f.qn)
    exact le_trans (d.upper f u g1 l1 v0 vm) (le_add_of_nonneg_right
      (mul_nonneg s (le_max_left _ _)))
  rw [d.low f u]
  apply capped d.a0 d.az l0 l1 f.pn f.qn w0 u v0 vm d.d.m d.kp
  rw [← d.low f le_rfl]
  exact can_pay f le_rfl g1

end Choice

end Curve

#print axioms Curve.can_pay
#print axioms Curve.Choice.upper
#print axioms Curve.Choice.guarantee
end Erdos1020.Slice.Traces.Low
