import Erdos1020General.LinkPriceBudget

/-! The two upper comparisons, with a credit for unused first-degree
variance. No lower bound specific to the far interval is used. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces.Pencil.Calc
attribute [local instance] reals
variable {f : Factors ℝ} {e : ℝ}
variable {s : Numbers} {Γ t H₀ p w V : ℝ}

theorem dist_fee {d q x A F Y z u j D t w : ℝ} (hd : 0 < d) (hu : 0 < u)
    (ratio : d/(1+d) = x/F) (limit : D < u*t)
    (price : x^2*t+u*z^2 ≤ 4*q*x*w)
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
  linarith only [g,mul_le_mul_of_nonneg_left limit.le (sq_nonneg x),
    mul_le_mul_of_nonneg_right price hu.le]

theorem combine_fees {q x w z b B e u M P V J C Y pi price gamma : ℝ}
    (hq : 0 < q) (hx : 0 < x) (hu : 0 < u)
    (high : q*(M+(1+B)*P-b*q*u-(1+B*e)*(-z*u)-B*V)+x*Y ≤ q*x*w*u)
    (mix : B*V ≤ u*(x*price)+B*P)
    (prod : -(q*C*J+q*u*pi) ≤ Y)
    (line : price+pi+w ≤ gamma) :
    M+P ≤ u*(b*q-(1+B*e)*z+x*gamma)+x*C*J := by
  apply (mul_le_mul_iff_right₀ hq).mp
  linarith only [high,mul_le_mul_of_nonneg_left mix hq.le,
    mul_le_mul_of_nonneg_left prod hx.le,mul_le_mul_of_nonneg_left line (mul_pos (mul_pos hq hu) hx).le]

theorem Observed.roof_limit (v : Observed n m r s) (g : Regular (actual n m r) s.e)
    (b : Budget (actual n m r) s.e Γ t H₀ p w) :
    let f := actual n m r
    s.m+(1-f.B)*s.p ≤ (1-s.e)*goalRate f s.e Γ+f.x*f.charge*s.j2 := by
  intro f
  have pos := (charge_bounds g.toBasic g.theta g.bound).1
  by_contra! h
  have low := (le_add_of_nonneg_right (mul_nonneg (mul_pos g.x0 pos).le v.j0)).trans_lt h
  have lim := v.roof g b low
  have r := v.high
  rw [slack_eq] at r
  let q := f.q s.e
  let Y := s.m+(1+f.B)*s.p-f.b*q*(1-s.e)-(1+f.B*s.e)*(-f.zeta*(1-s.e))-f.B*s.vj
  have u := sub_pos.mpr g.e1
  have z := dist_fee (A := 1-f.B) (q := q) (Y := Y) (j := s.jz)
    (z := f.zeta) (w := w) g.rho u g.ratio lim b.dist r
  have y := combine_fees (B := f.B) (b := f.b) (C := f.charge) (z := f.zeta) (e := s.e)
    (V := s.vj) (gamma := Γ) (pi := p) (price := mixedBudget f s.e H₀)
    (g.toBasic.q g.e0) g.x0 u z (v.mix_fee g b lim) (v.prod_fee g b) b.total
  exact h.not_ge ((add_le_add_right (mul_le_of_le_one_left v.p0
    (sub_le_self 1 g.B0.le)) _).trans y)

theorem Observed.upper (v : Observed n m r s) (g : Regular (actual n m r) s.e)
    (b : Budget (actual n m r) s.e Γ t H₀ p w) :
    let f := actual n m r
    mix f s.m s.p ≤ bill f s.j2 + (1-f.xi)*((1-s.e)*goalRate f s.e Γ) := by
  intro f
  have i : 0 < 1-f.xi := by linarith only [g.bound]
  have h := mul_le_mul_of_nonneg_left (v.roof_limit g b) i.le
  have z := mul_nonneg (sub_nonneg.mpr g.bound) (mul_nonneg g.B1.le v.p0)
  rw [(charge_bounds g.toBasic g.theta g.bound).2.2,mix]
  linarith only [h,z]

theorem Observed.enhanced (v : Observed n m r s) (g : Regular (actual n m r) s.e)
    (b : Budget (actual n m r) s.e Γ t H₀ p w)
    (hv : let f := actual n m r
          V ≤ (credit f s.e Γ-f.x^2*(ratio f+f.x^4))*(1-s.e))
    (vs : 0 ≤ s.v) :
    let f := actual n m r
    mix f s.m s.p + (1-f.xi)*f.b*max 0 (V-s.v) ≤
      bill f s.j2 + (1-f.xi)*((1-s.e)*goalRate f s.e Γ) := by
  intro f
  rcases le_total (V-s.v) 0 with l|l
  · rw [max_eq_left l,mul_zero,add_zero]
    exact v.upper g b
  rw [max_eq_right l]
  have i : 0 < 1-f.xi := by linarith only [g.bound]
  have h : s.D ≤ (ratio f+f.x^4)*(1-s.e) :=
    (le_add_of_nonneg_left vs).trans ((v.ceiling g).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ g.saving) (sub_nonneg.mpr g.e1.le)))
  have a : V+f.x^2*s.D ≤ credit f s.e Γ*(1-s.e) := by
    linarith only [hv,mul_le_mul_of_nonneg_left h (sq_nonneg f.x)]
  have z := mul_le_mul_of_nonneg_left a g.b0.le
  rw [← mul_assoc,credit_eq g.toBasic] at z
  have u : s.m+(1-f.B)*s.p+f.b*(V-s.v) ≤ (1-s.e)*goalRate f s.e Γ := by
    linarith only [v.first,z]
  obtain ⟨j,_,eq⟩ := charge_bounds g.toBasic g.theta g.bound
  have y := mul_nonneg (sub_nonneg.mpr g.bound) (mul_nonneg g.B1.le v.p0)
  have pay := mul_nonneg i.le (mul_nonneg (mul_pos g.x0 j).le v.j0)
  rw [eq,mix]
  linarith only [mul_le_mul_of_nonneg_left u i.le,y,pay]

#print axioms dist_fee
#print axioms combine_fees
#print axioms Observed.roof_limit
#print axioms Observed.upper
#print axioms Observed.enhanced
end Erdos1020.Slice.LinkPrice
