import Erdos1020General.LinkPriceKnots

/-! Move the origin from zero to the insertion shift. Use the same price on
both sides of the cut. The coefficient on the shortfall decreases by a*l*s. -/

noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces.Low.Curve

variable {C H M g a p s q z l w v A : ℝ} {P L : ℝ → ℝ}

structure Cut (C H M g a p s q z l A : ℝ) : Prop where
  caps : Caps C H M g
  l0 : 0 < l
  l1 : l ≤ 1-g
  q0 : 0 ≤ q
  aq : q ≤ (1-g)*a
  cut : (1-g)*a ≤ q+z
  a0 : 0 < a
  gap : a < C+H*a
  A0 : 0 < A
  origin : A = p+(a-q)*s
  pay : a*p+(M+g*a^2)*s = 1
  cap : (M+(1-g)*a*(C+H*a))*s ≤ 1

namespace Cut

variable (d : Cut C H M g a p s q z l A)
include d

theorem unit : l ≤ 1 := d.l1.trans (sub_le_self _ d.caps.g0)
theorem qa : q ≤ a := d.aq.trans (mul_le_of_le_one_left d.a0.le (sub_le_self _ d.caps.g0))

theorem below_cut (sn : 0 ≤ s) : 0 ≤ A-a*l*s := by
  have t := mul_le_mul_of_nonneg_left d.l1 d.a0.le
  have h : q ≤ (1-g)*(C+H*a) :=
    d.aq.trans (mul_le_mul_of_nonneg_left d.gap.le (sub_nonneg.mpr d.caps.g1.le))
  have b : q*s ≤ p+g*a*s := by
    apply le_of_mul_le_mul_left _ d.a0
    linarith only [d.pay,d.cap,mul_le_mul_of_nonneg_left h (mul_nonneg d.a0.le sn)]
  linarith only [d.origin,b,mul_le_mul_of_nonneg_right t sn]

theorem left (u : w ≤ a) (h : q ≤ l*w) (sn : 0 ≤ s) :
    1 ≤ w*(p+(a-w)*s)+(M+(1-l)*w^2)*s +
      (A-a*l*s)/l*max 0 (q+z-l*w) := by
  have pos := d.below_cut sn
  have le : l*(a-w) ≤ max 0 (q+z-l*w) :=
    le_max_of_le_right (by linarith only [d.cut,mul_le_mul_of_nonneg_right d.l1 d.a0.le])
  have t := mul_le_mul_of_nonneg_left le (div_nonneg pos d.l0.le)
  rw [← mul_assoc,div_mul_cancel₀ _ d.l0.ne'] at t
  linarith only [d.pay,t,mul_le_mul_of_nonneg_right d.l1 (mul_nonneg (sq_nonneg a) sn),
    mul_nonneg (sub_nonneg.mpr u) (mul_nonneg (sub_nonneg.mpr h) sn),
    congrArg (fun x => x*(a-w)) d.origin]

theorem guarantee (f : Polygon C H M g a p s P L) (h : q ≤ l*w) (v : ℝ) :
    1 ≤ payment P L a l w v + s*max 0 (M-v) + (A-a*l*s)/l*max 0 (q+z-l*w) := by
  have e : payment P L a l w M ≤ payment P L a l w v + s*max 0 (M-v) := by
    have r := f.range w
    have c := mul_le_mul_of_nonneg_left (le_max_right 0 (M-v)) r.1
    have b := mul_le_mul_of_nonneg_right r.2 (le_max_left 0 (M-v))
    unfold payment
    linarith only [b,c]
  apply le_trans _ (add_le_add e le_rfl)
  rcases le_total a w with u|u
  · have g1 : g ≤ 1-l := by linarith only [d.l1]
    exact (can_pay f u g1).trans (le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (d.below_cut f.qn) d.l0.le) (le_max_left _ _)))
  rw [payment,max_eq_left u,f.slope,f.line w (u.trans d.gap.le)]
  exact d.left u h f.qn

theorem keep (f : Polygon C H M g a p s P L) (h : q ≤ l*w) :
    0 ≤ P w+(1-l)*w*L (max a w) ∧ P w+(1-l)*w*L (max a w) ≤ A ∧
      A-(w-q)*s ≤ P w+(1-l)*w*L (max a w) := by
  have wn := nonneg_of_mul_nonneg_right (d.q0.trans h) d.l0
  have qw := h.trans (mul_le_of_le_one_left wn d.unit)
  have f0 : P q = A := (f.line _ (d.qa.trans d.gap.le)).trans d.origin.symm
  have sn := (f.range w).1
  have t := mul_nonneg (mul_nonneg (sub_nonneg.mpr d.unit) wn) sn
  have lo := f.below d.gap.le qw
  have hi := (f.mono q w qw).2
  rw [f0] at hi lo
  exact ⟨add_nonneg (f.pos _) t,by linarith only [lo,mul_le_mul_of_nonneg_right h sn],
    by linarith only [hi,t]⟩

end Cut

#print axioms Cut.below_cut
#print axioms Cut.guarantee
#print axioms Cut.keep
end Erdos1020.Slice.LinkPrice
