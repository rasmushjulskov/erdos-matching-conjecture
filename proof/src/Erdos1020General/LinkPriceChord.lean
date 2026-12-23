import Erdos1020General.RankQuote

/-! Interpolating the payment when the gap increases and the quadratic
coefficient is positive. We keep the original price and slope functions. -/

noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces.Low.Curve

variable {a b w q t g C H M p : ℝ}

structure Caps (C H M g : ℝ) : Prop where
  c : 0 < C
  h : 0 < H
  m : 0 < M
  g0 : 0 ≤ g
  g1 : g < 1
  height : M*(H-1) ≤ (1-g)*C^2

theorem excess_square (j : Chord H a b w q t) (ba : b = C+H*a)
    (an : 0 ≤ a) (c : 0 ≤ C) :
    0 ≤ (w-a)*(b^2-w^2)*(q-t) +
      w^2*((b-a)*Traces.Low.Curve.blend (b-w) (w-a) H q t-((b-w)*q+(w-a)*t)) := by
  have v := sub_nonneg.mpr j.u
  have e := sub_nonneg.mpr j.l
  have l := sub_nonneg.mpr j.ord
  have d : 0 ≤ (b-w+H*(w-a))*(b+w)+w^2*(1-H) := by
    have wn := an.trans j.l
    have bn := wn.trans j.u
    have h : b-w+H*(w-a) = C+(H-1)*w := by rw [ba]; ring
    have z := mul_nonneg j.denom.le bn
    linarith only [z,mul_nonneg c wn,congrArg (fun s => s*w) h]
  apply nonneg_of_mul_nonneg_right _ j.denom
  rw [mul_add,mul_left_comm _ (w^2),j.excess]
  convert mul_nonneg (mul_nonneg (mul_nonneg e v) l) d using 1
  ring

theorem interpolation (j : Chord H a b w q t) (d : Caps C H M g)
    (ba : b = C+H*a) (an : 0 ≤ a)
    (lo : 1 ≤ amount M g a (p+(b-a)*q) q) (hi : 1 ≤ amount M g b p t) :
    1 ≤ amount M g w (p+(b-w)*q) (Traces.Low.Curve.blend (b-w) (w-a) H q t) := by
  rcases le_or_gt H 1 with h|h
  · exact j.price ⟨d.c,d.h,d.m,d.g0,d.g1.le,Or.inl h,
      (mul_nonpos_of_nonneg_of_nonpos d.m.le (sub_nonpos.mpr h)).trans (sq_nonneg _)⟩ ba an lo hi
  have r := sub_pos.mpr d.g1
  have v : C ≤ b-a := by linarith only [ba,mul_nonneg (sub_nonneg.mpr h.le) an]
  have z : M/(1-g)*(H-1) ≤ (b-a)^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ r,mul_comm _ (1-g)]
    exact d.height.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.c.le v 2) r.le)
  have f := mul_nonneg r.le (j.long h.le (div_pos d.m r) z)
  rw [mul_add,← mul_assoc (1-g) (M/(1-g)),mul_div_cancel₀ _ r.ne'] at f
  apply le_of_mul_le_mul_left _ (sub_pos.mpr j.lt)
  rw [interpolate (t := t)]
  linarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr j.u),
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr j.l),f,
    mul_nonneg d.g0 (excess_square j ba an d.c.le)]

theorem prepend (d : Caps C H M g) (ba : b = C+H*a) (an : 0 ≤ a)
    (lt : a < b) (ord : t ≤ q) (e : 1 ≤ amount M g a (p+(b-a)*q) q)
    (tail : Has C H M g b p t) :
    Has C H M g a (p+(b-a)*q) q := by
  obtain ⟨P,L,f⟩ := tail
  have j : Step H C a b q t := ⟨d.h,ba,lt,ord⟩
  have o := f.qn.trans ord
  refine ⟨Traces.Low.Curve.join P b p q,slope L a b H q t,
    add_nonneg f.pn (mul_nonneg (sub_nonneg.mpr lt.le) o),
    o,f.bound ord,?_,j.start L,fun _ => j.slopes f,fun _ _ => f.paste j.next ord,
    fun _ u _ h => j.left f u h,fun _ u _ h => j.right f u h,?_⟩
  · intro x l
    rw [Traces.Low.Curve.join,ite_eq_left (ba ▸ l : x ≤ b)]
    ring
  intro u h
  by_cases v : u ≤ b
  · rw [Traces.Low.Curve.join,ite_eq_left v,slope,ite_eq_left v]
    exact interpolation (j.chord f.qn h v) d ba an e (f.paid j.next)
  have l := le_of_not_ge v
  rw [f.right j.next l,slope,ite_eq_right v]
  exact f.pay u l

#print axioms excess_square
#print axioms interpolation
#print axioms prepend
end Erdos1020.Slice.LinkPrice
