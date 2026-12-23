import Erdos1020General.RankGoal

/-! A linear price on each of two consecutive intervals. The chord to C+H w has a slope between their slopes. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Curve
variable {a b c d f g h k l p q s t u w x y z C M₀ H₀ : ℝ}

structure Caps (C H₀ M₀ g : ℝ) : Prop where
  c : 0 < C
  h : 0 < H₀
  m : 0 < M₀
  g0 : 0 ≤ g
  g1 : g ≤ 1
  side : H₀ ≤ 1 ∨ g = 0
  height : M₀*(H₀-1) ≤ C^2

def blend (A B H₀ q t : ℝ) := (A*q+H₀*B*t)/(A+H₀*B)

structure Chord (H₀ a b w q t : ℝ) : Prop where
  h : 0 < H₀
  lt : a < b
  l : a ≤ w
  u : w ≤ b
  tn : 0 ≤ t
  ord : t ≤ q

namespace Chord
variable (j : Chord H₀ a b w q t)
include j

theorem denom : 0 < b-w+H₀*(w-a) := by
  rcases j.l.eq_or_lt with h|h
  · rw [← h,sub_self,mul_zero,add_zero]
    exact sub_pos.mpr j.lt
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr j.u) (mul_pos j.h (sub_pos.mpr h))

theorem bound :
    t ≤ blend (b-w) (w-a) H₀ q t ∧ blend (b-w) (w-a) H₀ q t ≤ q := by
  rw [blend,le_div_iff₀ j.denom,div_le_iff₀ j.denom]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr j.u) (sub_nonneg.mpr j.ord)]
  · linarith only [mul_nonneg (mul_nonneg j.h.le (sub_nonneg.mpr j.l)) (sub_nonneg.mpr j.ord)]

theorem eval :
    (b-w+H₀*(w-a))*blend (b-w) (w-a) H₀ q t = (b-w)*q+H₀*(w-a)*t :=
  mul_div_cancel₀ _ j.denom.ne'

theorem excess :
    (b-w+H₀*(w-a))*((b-a)*blend (b-w) (w-a) H₀ q t-((b-w)*q+(w-a)*t)) =
      (1-H₀)*(b-w)*(w-a)*(q-t) := by
  linear_combination (b-a)*j.eval

theorem short (h : H₀ ≤ 1) :
    0 ≤ (b-a)*blend (b-w) (w-a) H₀ q t-((b-w)*q+(w-a)*t) := by
  apply nonneg_of_mul_nonneg_right _ j.denom
  rw [j.excess]
  exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr j.u))
    (sub_nonneg.mpr j.l)) (sub_nonneg.mpr j.ord)

theorem long (h : 1 ≤ H₀) (m : 0 < M₀) (s : M₀*(H₀-1) ≤ (b-a)^2) :
    0 ≤ (b-a)*q*((b-w)*(w-a))+
      M₀*((b-a)*blend (b-w) (w-a) H₀ q t-((b-w)*q+(w-a)*t)) := by
  apply nonneg_of_mul_nonneg_right _ j.denom
  have a0 := mul_nonneg (sub_nonneg.mpr j.u) (sub_nonneg.mpr j.l)
  have f : M₀*(H₀-1) ≤ (b-w+H₀*(w-a))*(b-a) := by
    have e : b-a ≤ b-w+H₀*(w-a) := by
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr j.l)]
    rw [sq] at s
    exact s.trans (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr j.lt.le))
  have g' := mul_le_mul f (sub_le_self q j.tn) (sub_nonneg.mpr j.ord)
    (mul_nonneg j.denom.le (sub_nonneg.mpr j.lt.le))
  rw [mul_add,mul_left_comm _ M₀,j.excess]
  linarith only [mul_le_mul_of_nonneg_right g' a0]

end Chord

end Curve

#print axioms Curve.Chord.bound
#print axioms Curve.Chord.excess
#print axioms Curve.Chord.short
#print axioms Curve.Chord.long
end Erdos1020.Slice.Traces.Low
