import Erdos1020General.RankPrice

/-! Below the first knot the response is concave in the inserted value and affine in the variance. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Curve
variable {a b c d g h k l p q s t u v w x y z C M₀ H₀ : ℝ}

def line (a b t : ℝ) := a+(b-a)*t

def below (p q z l w v : ℝ) := w*(p+z*q)+(v-l*w^2)*q

theorem interpolate_line {j : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (l0 : 0 ≤ l) (q0 : 0 ≤ q)
    (e : c ≤ below p q z l a u) (f : d ≤ below p q z l b j) :
    line c d t ≤ below p q z l (line a b t) (line u j t) := by
  have g := mul_nonneg (mul_nonneg (mul_nonneg l0 q0) (sq_nonneg (a-b)))
    (mul_nonneg t0 (sub_nonneg.mpr t1))
  unfold line below at *
  linarith only [g,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr t1),
    mul_le_mul_of_nonneg_left f t0]

theorem between (l0 : 0 ≤ l) (q0 : 0 ≤ q) (e : c ≤ below p q z l a v)
    (f : c ≤ below p q z l b v) (u : a ≤ w) (t : w ≤ b) :
    c ≤ below p q z l w v := by
  rcases (u.trans t).eq_or_lt with h|h
  · have := le_antisymm u (t.trans_eq h.symm)
    rwa [← this]
  have s := sub_pos.mpr h
  have lo := div_nonneg (sub_nonneg.mpr u) s.le
  have hi := (div_le_one s).mpr (sub_le_sub t (le_refl a))
  have g := interpolate_line lo hi l0 q0 e f
  rw [show line a b ((w-a)/(b-a)) = w by
    rw [line,mul_div_cancel₀ _ s.ne']; ring] at g
  simpa [line] using g

theorem capped (a0 : 0 ≤ a) (az : a ≤ z) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (p0 : 0 ≤ p) (q0 : 0 ≤ q) (w0 : 0 ≤ w) (wz : w ≤ z) (v0 : 0 ≤ v) (vm : v ≤ M₀)
    (m : 0 < M₀) (h : k ≤ a*p) (e : 1 ≤ below p q z l z M₀) :
    line k 1 (v/M₀) ≤ below p q z l w v+(p+z*q)*max 0 (line a z (v/M₀)-w) := by
  have r := div_nonneg v0 m.le
  have t := (div_le_one m).mpr vm
  have u : 0 ≤ line a z (v/M₀) := add_nonneg a0 (mul_nonneg (sub_nonneg.mpr az) r)
  have f : k ≤ below p q z l a 0 := by
    have d := sub_nonneg.mpr ((mul_le_of_le_one_left a0 l1).trans az)
    unfold below
    linarith only [h,mul_nonneg (mul_nonneg a0 q0) d]
  have y := interpolate_line r t l0 q0 f e
  have x : k ≤ below p q z l z 0 := by
    have d := mul_nonneg (mul_nonneg (sub_nonneg.mpr l1) q0) (sq_nonneg z)
    unfold below
    linarith only [h,d,mul_le_mul_of_nonneg_right az p0]
  have j := interpolate_line r t l0 q0 x e
  have val : line 0 M₀ (v/M₀) = v := by rw [line,sub_zero,zero_add,mul_div_cancel₀ _ m.ne']
  rw [val] at y j
  rw [show line z z (v/M₀) = z by simp [line]] at j
  rcases le_total (line a z (v/M₀)) w with g|g
  · rw [max_eq_left (sub_nonpos.mpr g),mul_zero,add_zero]
    exact between l0 q0 y j g wz
  rw [max_eq_right (sub_nonneg.mpr g)]
  have d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w0 g 2) (mul_nonneg l0 q0)
  unfold below at y ⊢
  linarith only [d,y]

end Curve

#print axioms Curve.interpolate_line
#print axioms Curve.between
#print axioms Curve.capped
end Erdos1020.Slice.Traces.Low
