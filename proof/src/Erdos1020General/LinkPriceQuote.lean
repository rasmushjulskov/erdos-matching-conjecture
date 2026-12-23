import Erdos1020General.LinkPriceShift

/-! A normalized price on the shifted section. Unlike the low-region
price its origin is q, and the shortfall coefficient is strictly cheaper
when the initial slope is positive. -/

noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces.Low.Curve

variable {C H M g a p s q z l w v A k : ℝ} {P L : ℝ → ℝ}

/-- The price is divided by its value at q. Its maximum slope on the
support is k, so the normalized variance charge is l*k. -/
structure Quote (C H M a q z l A k : ℝ) (P L : ℝ → ℝ) : Prop where
  pos : 0 < A
  rate : 0 ≤ k
  reserve : 0 ≤ 1-a*l*k
  drop : ∀ x, q ≤ x → 0 ≤ 1-P x ∧ 1-P x ≤ (x-q)*k
  slopes : ∀ w, 0 ≤ L w ∧ L w ≤ k
  signs : ∀ w x, x ≤ C+H*w →
    0 ≤ (w-x)*error P L w x
  lip : ∀ w x, |error P L w x| ≤ k*|x-w|
  keep : ∀ w, q ≤ l*w → 0 ≤ retained l P L w ∧ retained l P L w ≤ 1 ∧
    1-retained l P L w ≤ (w-q)*k
  pay : ∀ w, q ≤ l*w → ∀ v, l/A ≤ income l v P L w +
    l*k*max 0 (M-v)+(1-a*l*k)*max 0 (q+z-l*w)

theorem normalized (d : Cut C H M g a p s q z l A)
    (f : Polygon C H M g a p s P L) :
    Quote C H M a q z l A (s/A) (fun u => P u/A) (fun w => L (max a w)/A) := by
  have ap := d.A0
  have lp := d.l0
  have e : P q = A := (f.line _ (d.qa.trans d.gap.le)).trans d.origin.symm
  have one : 1 = A/A := (div_self ap.ne').symm
  have ee (w u : ℝ) : error (fun x => P x/A) (fun y => L (max a y)/A) w u =
      (P u-P w+(u-w)*L (max a w))/A := by unfold error; ring
  refine ⟨ap,div_nonneg f.qn ap.le,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← mul_div_assoc,sub_nonneg,div_le_one ap]
    exact sub_nonneg.mp (d.below_cut f.qn)
  · intro x hx
    have r := f.mono q x hx
    rw [e] at r
    rw [one,← sub_div,← mul_div_assoc]
    exact ⟨div_nonneg r.1 ap.le,div_le_div_of_nonneg_right r.2 ap.le⟩
  · exact fun w => ⟨div_nonneg (f.range w).1 ap.le,
      div_le_div_of_nonneg_right (f.range w).2 ap.le⟩
  · intro w x hx
    rw [ee,← mul_div_assoc]
    exact div_nonneg (f.sign d.caps.h d.gap.le hx) ap.le
  · intro w x
    rw [ee,abs_div,abs_of_pos ap,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (f.lip _ _) ap.le
  · intro w hw
    have r := d.keep f hw
    rw [retained,← mul_div_assoc,← add_div]
    exact ⟨div_nonneg r.1 ap.le,(div_le_one ap).mpr r.2.1,by
      rw [← mul_div_assoc,sub_le_comm]
      conv_lhs => rw [one,← sub_div]
      exact div_le_div_of_nonneg_right r.2.2 ap.le⟩
  intro w hw v
  have r := mul_le_mul_of_nonneg_left (d.guarantee f hw v) (div_nonneg lp.le ap.le)
  rw [mul_one] at r
  apply r.trans_eq
  unfold payment income
  field_simp

def start (k : Knot ℝ) (a q : ℝ) := (k.p+(a-q)*k.s)/k.d

theorem quote (d : Caps C H M g) (l0 : 0 < l) (l1 : l ≤ 1-g)
    (q0 : 0 ≤ q) (aq : q ≤ (1-g)*a) (cut : (1-g)*a ≤ q+z)
    (a0 : 0 < a) (gap : a < C+H*a) {u : Knot ℝ} (f : Valid C H M g a u) :
    ∃ P L, Quote C H M a q z l (start u a q) (u.s/(u.p+(a-q)*u.s)) P L := by
  have qa : q ≤ a := aq.trans (mul_le_of_le_one_left a0.le (sub_le_self _ d.g0))
  have ap := add_pos_of_pos_of_nonneg f.pos (mul_nonneg (sub_nonneg.mpr qa) f.nonneg)
  have dp := f.den
  have e : Cut C H M g a (u.p/u.d) (u.s/u.d) q z l (start u a q) := by
    refine ⟨d,l0,l1,q0,aq,cut,a0,gap,div_pos ap dp,?_,?_,?_⟩
    · rw [← mul_div_assoc,← add_div,start]
    · rw [← mul_div_assoc,← mul_div_assoc,← add_div,f.amount,div_self dp.ne']
    rw [← mul_div_assoc,div_le_one dp]
    exact f.cap
  obtain ⟨P,L,h⟩ := f.has
  have t := normalized e h
  rw [start,div_div_div_cancel_right₀ dp.ne'] at t
  exact ⟨_,_,t⟩

#print axioms normalized
#print axioms quote
end Erdos1020.Slice.LinkPrice
