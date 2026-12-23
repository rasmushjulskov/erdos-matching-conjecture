import Erdos1020General.RankChord

/-! Two endpoint tests imply the pointwise price inequality on the full intervening interval. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Curve
variable {a b c d f g h k l p q s t u w x y z C M₀ H₀ : ℝ}

def amount (M₀ g w p q : ℝ) := w*p+(M₀+g*w^2)*q

theorem interpolate :
    (b-a)*amount M₀ g w (p+(b-w)*q) l =
      (b-w)*amount M₀ g a (p+(b-a)*q) q+(w-a)*amount M₀ g b p t+
      (1-g)*((b-a)*q*((b-w)*(w-a)))+
      g*((w-a)*(b^2-w^2)*(q-t))+
      (M₀+g*w^2)*((b-a)*l-((b-w)*q+(w-a)*t)) := by
  unfold amount
  ring

namespace Chord
variable (j : Chord H₀ a b w q t)
include j

theorem positive (d : Caps C H₀ M₀ g) (ba : b = C+H₀*a) (an : 0 ≤ a) :
    0 ≤ (1-g)*((b-a)*q*((b-w)*(w-a)))+
      g*((w-a)*(b^2-w^2)*(q-t))+
      (M₀+g*w^2)*((b-a)*blend (b-w) (w-a) H₀ q t-((b-w)*q+(w-a)*t)) := by
  rcases le_or_gt H₀ 1 with h|hu
  · have s := sub_nonneg.mpr (pow_le_pow_left₀ (an.trans j.l) j.u 2)
    exact add_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr d.g1) (mul_nonneg (mul_nonneg (sub_nonneg.mpr j.lt.le)
        (j.tn.trans j.ord)) (mul_nonneg (sub_nonneg.mpr j.u) (sub_nonneg.mpr j.l))))
      (mul_nonneg d.g0 (mul_nonneg (mul_nonneg (sub_nonneg.mpr j.l) s)
        (sub_nonneg.mpr j.ord)))) (mul_nonneg (add_nonneg d.m.le (mul_nonneg d.g0
          (sq_nonneg _))) (j.short h))
  have h := hu.le
  have v : C ≤ b-a := by linarith only [ba,mul_nonneg (sub_nonneg.mpr h) an]
  rw [d.side.resolve_left hu.not_ge,sub_zero,one_mul,zero_mul,zero_mul,add_zero,add_zero]
  exact j.long h d.m (d.height.trans (pow_le_pow_left₀ d.c.le v 2))

theorem price (d : Caps C H₀ M₀ g) (ba : b = C+H₀*a) (an : 0 ≤ a)
    (lo : 1 ≤ amount M₀ g a (p+(b-a)*q) q) (hi : 1 ≤ amount M₀ g b p t) :
    1 ≤ amount M₀ g w (p+(b-w)*q) (blend (b-w) (w-a) H₀ q t) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr j.lt)
  rw [interpolate (t := t)]
  linarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr j.u),
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr j.l),j.positive d ba an]

end Chord

end Curve

#print axioms Curve.interpolate
#print axioms Curve.Chord.price
end Erdos1020.Slice.Traces.Low
