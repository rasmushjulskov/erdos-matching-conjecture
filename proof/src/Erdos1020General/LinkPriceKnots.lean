import Erdos1020General.LinkPriceChord

/-! Division-free recurrence of the price, the positive denominator and
the first slope. The invariant on the slope is also used below the cut. -/

noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces.Low.Curve

structure Knot (α : Type) where
  p : α
  d : α
  s : α

def knots {α : Type} [One α] [Zero α] [Add α] [Mul α] [Sub α]
    (C H M g : α) : ℕ → α → Knot α
  | 0, a => ⟨1,a,0⟩
  | n+1, a =>
    let b := C+H*a
    let l := knots C H M g n b
    let h := M+g*(a*a)
    ⟨(b-a)*l.d+h*l.p,(h+a*(b-a))*l.d,l.d-a*l.p⟩

structure Valid (C H M g a : ℝ) (k : Knot ℝ) : Prop where
  den : 0 < k.d
  pos : 0 < k.p
  nonneg : 0 ≤ k.s
  amount : a*k.p+(M+g*a^2)*k.s = k.d
  cap : (M+(1-g)*a*(C+H*a))*k.s ≤ k.d
  has : Has C H M g a (k.p/k.d) (k.s/k.d)

variable {C H M g a b p d s : ℝ}

theorem order_step (e : b*p+(M+g*b^2)*s = d)
    (l : 0 < a) (ab : a < b) (m : 0 < M) (gn : 0 ≤ g)
    (cap : (M+(1-g)*a*b)*s ≤ d) :
    let f := M+g*(a*a)+a*(b-a)
    f*s ≤ d-a*p ∧ (M+(1-g)*a*b)*(d-a*p) ≤ f*d := by
  dsimp only
  have bn := l.trans ab
  constructor
  · apply le_of_mul_le_mul_left _ bn
    linarith only [mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr ab.le),
      congrArg (fun x => a*x) e]
  apply le_of_mul_le_mul_left _ bn
  linarith only [mul_le_mul_of_nonneg_left cap
    (show 0 ≤ a*(M+g*b^2) by positivity),congrArg (fun x => a*(M+(1-g)*a*b)*x) e]

theorem valid (d : Caps C H M g) (n : ℕ) (h : 0 < a) (e : a < C+H*a) :
    Valid C H M g a (knots C H M g n a) := by
  induction n generalizing a with
  | zero =>
    simp only [knots]
    refine ⟨h,one_pos,le_rfl,by simp,by simpa using h.le,?_⟩
    change Has C H M g a (1/a) (0/a)
    rw [zero_div]
    exact end_line (by positivity) (by rw [mul_one_div,div_self h.ne'])
  | succ n ih =>
    let b := C+H*a
    have ab : a < b := e
    have bp := h.trans ab
    have bn : b < C+H*b := add_lt_add_right (mul_lt_mul_of_pos_left ab d.h) C
    let k := knots C H M g n b
    have v : Valid C H M g b k := ih bp bn
    let u := M+g*(a*a)
    let f := u+a*(b-a)
    have cap : (M+(1-g)*a*b)*k.s ≤ k.d := by
      apply le_trans _ v.cap
      have l := mul_le_mul ab.le bn.le bp.le bp.le
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (by
        rw [mul_assoc (1-g), mul_assoc (1-g)]
        exact mul_le_mul_of_nonneg_left l (sub_nonneg.mpr d.g1.le))) v.nonneg
    have ord := order_step v.amount h ab d.m d.g0 cap
    have up : 0 < u := add_pos_of_pos_of_nonneg d.m (mul_nonneg d.g0 (mul_pos h h).le)
    have fp : 0 < f := add_pos up (mul_pos h (sub_pos.mpr ab))
    have den := mul_pos fp v.den
    have l : k.s/k.d ≤ (k.d-a*k.p)/(f*k.d) := by
      rw [div_le_div_iff₀ v.den den, ← mul_assoc, mul_comm k.s f]
      exact mul_le_mul_of_nonneg_right ord.1 v.den.le
    have val : ((b-a)*k.d+u*k.p)/(f*k.d) =
        k.p/k.d+(b-a)*((k.d-a*k.p)/(f*k.d)) := by
      have kd := v.den
      field_simp
      unfold f
      ring
    have pay : a*((b-a)*k.d+u*k.p)+(M+g*a^2)*(k.d-a*k.p) = f*k.d := by
      unfold f u
      ring
    have ps : 0 < (b-a)*k.d+u*k.p := add_pos (mul_pos (sub_pos.mpr ab) v.den)
      (mul_pos up v.pos)
    rw [knots]
    refine ⟨den,ps,(mul_nonneg fp.le v.nonneg).trans ord.1,pay,ord.2,?_⟩
    change Has C H M g a (((b-a)*k.d+u*k.p)/(f*k.d)) ((k.d-a*k.p)/(f*k.d))
    rw [val]
    apply LinkPrice.prepend d rfl h.le ab l _ v.has
    rw [amount,← val,← mul_div_assoc,← mul_div_assoc,← add_div,pay,div_self den.ne']

#print axioms order_step
#print axioms valid
end Erdos1020.Slice.LinkPrice
