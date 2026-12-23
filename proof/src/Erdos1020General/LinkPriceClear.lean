import Erdos1020General.LinkPriceFinish

/-! Clear the positive knot denominator and the numerator at the
translated origin. The three signs have degrees 10, 20 and 12. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}
variable {b : Fees ℝ}
variable {c : LineData ℝ} {P : ℝ}
variable {u : Tariff ℝ}
variable {d : Burden ℝ}

def clearedFee (z : Axis ℝ) (d : Burden ℝ) (P a A S : ℝ) :=
  tangent P*(14/25*d.kc*A+z.L*S*d.kd*(1-z.h*P/2))+
    P*(d.J*(A-a*z.l*S)+z.L*S*d.extra P)+z.L*S*d.ke

def advance (z : Axis ℝ) (c : LineData ℝ) (d : Burden ℝ) (P a q A S D : ℝ) :=
  c.G*A+P*(z.l*D-q*A-c.mu*A+z.X*c.t*P*A)-z.X*clearedFee z d P a A S

theorem clear_fee {A S : ℝ} (h : 0 < A) :
    fee z d P a (S/A)*A = clearedFee z d P a A S := by
  unfold fee clearedFee
  field_simp

theorem favor {A S D q : ℝ} (h : 0 < A) (v : 0 < D)
    (x : 0 < d.kv*A-z.L*S)
    (w : 0 < (14/25)^2*A^2-S*(D-q*A))
    (y : 0 < advance z c d P a q A S D) :
    Favorable z c d P a q (A/D) (S/A) := by
  constructor
  · rw [← mul_div_assoc]
    exact ((div_lt_iff₀ h).mpr (sub_pos.mp x)).le
  · rw [one_div,inv_div]
    field_simp
    linarith only [w]
  · have g : z.l/(A/D)*A = z.l*D := by field_simp
    apply lt_of_mul_lt_mul_right _ h.le
    rw [mul_assoc,clear_fee h,add_mul,mul_assoc P,add_mul,sub_mul,sub_mul,g]
    unfold advance at y
    linarith only [y]

def tests (z : Axis ℝ) (c : LineData ℝ) (u : Tariff ℝ) (d : Burden ℝ) (P : ℝ) :=
  let A := u.numerator z P
  let r := u.steps z P
  0 < d.kv*A-z.L*r.s ∧ 0 < (14/25)^2*A^2-r.s*(r.d-u.q P*A) ∧
  0 < advance z c d P (u.knot z P) (u.q P) A r.s r.d

theorem profitable (t : GoodTariff z b u) (p₀ : 0 ≤ P) (p₁ : P ≤ 1) (g : tests z c u d P) :
    Profitable z c u d P :=
  favor (t.numerator p₀ p₁) (t.valid p₀ p₁).den g.1 g.2.1 g.2.2

#print axioms clear_fee
#print axioms favor
#print axioms profitable
end Erdos1020.Slice.LinkPrice
