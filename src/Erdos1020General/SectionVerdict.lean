import Erdos1020General.SectionNormPrice

/-! Combining the strict lower payment and the three prices excludes a
feasible tuple. This theorem applies to any choice of rational advice. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem upper_real {d q x A F Y z u j D t w : ℝ} (hd : 0 < d) (hu : 0 < u)
    (ratio : d/(1+d) = x/F) (limit : D < u*t)
    (price : 0 < 4*q*x*w-(x^2*t+u*z^2))
    (h : (1+d)*q*Y + d*A*j ≤ (1+d)/4*(x^2*D+(-z*u)^2)) :
    q*Y + x*(A/F*j) ≤ q*x*w*u := by
  have eq : (1+d)*(x*(A/F*j)) = d*A*j := by
    calc
      _ = (1+d)*(x/F)*A*j := by ring
      _ = _ := by rw [← ratio,mul_div_cancel₀ _ (by positivity)]
  have g : q*Y + x*(A/F*j) ≤ (x^2*D+(-z*u)^2)/4 := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 1+d)).mp
    rw [mul_add,eq]
    linarith only [h]
  linarith only [g,mul_le_mul_of_nonneg_left limit.le (sq_nonneg x),mul_pos hu price]

theorem incompatible {q x w z b B e u M P V J C Y pi price gamma : ℝ}
    (hq : 0 < q) (hx : 0 < x) (hu : 0 < u)
    (low : u*(b*q-(1+B*e)*z+x*gamma)+x*C*J < M+P)
    (high : q*(M+(1+B)*P-b*q*u-(1+B*e)*(-z*u)-B*V)+x*Y ≤ q*x*w*u)
    (mix : B*V ≤ u*price+B*P)
    (prod : -(q*C*J+q*u*pi) ≤ Y)
    (line : 0 < x*(gamma-w-pi)-price) : False := by
  linarith only [high,mul_lt_mul_of_pos_left low hq,mul_le_mul_of_nonneg_left mix hq.le,
    mul_le_mul_of_nonneg_left prod hx.le,mul_pos (mul_pos hq hu) line]

theorem verdict (d : Basic (actual n k r)) (u : Test (actual n k r) v) :
    Finish n k r := by
  intro s t
  let a := actual n k r
  let q := a.q s.e
  let Y := s.m+(1+a.B)*s.p-a.b*q*(1-s.e)-(1+a.B*s.e)*(-a.zeta*(1-s.e))-a.B*s.vj
  have h := t.high
  rw [slack_eq] at h
  have p := sub_pos.mpr t.open_end
  have l := (t.below d u).le
  have g := upper_real (A := 1-a.B) (q := q) (Y := Y) (j := s.jz)
    (z := a.zeta) (w := v.dist) d.rho p d.ratio (t.roof d u) (u.distance t.normal l) h
  exact incompatible (B := a.B) (b := a.b) (C := a.charge) (z := a.zeta) (e := s.e)
    (V := s.vj) (gamma := v.gamma) (pi := v.prod) (price := a.price v s.e)
    (d.q (u.left.le.trans t.normal)) d.x0 p ((t.front d u).both d t.p0)
    g (t.price d u) (t.product d u) (u.line t.normal l)

open Traces.Pencil Parameters

theorem finite_test (hk : 2 ≤ k) (hr : 3 ≤ r) (pop : n = (k+1)*r-1)
    (u : Test (Factors.params (Traces.Pencil.Calc.form (exactInputs k r))) v) :
    Finish n k r := by
  apply verdict (basic hk hr pop) (v := v)
  rwa [actual_eq hk hr pop]

#print axioms upper_real
#print axioms incompatible
#print axioms verdict
#print axioms finite_test
end
end Erdos1020.Slice.Ordered.Sections
