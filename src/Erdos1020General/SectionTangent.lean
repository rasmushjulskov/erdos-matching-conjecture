import Erdos1020General.SectionAffine

/-! A tangent to the reciprocal square reduces the last price to two endpoints. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem tangent {u c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (test : c < x^2*u) :
    0 < y^3*u-c*(3*y-2*x) := by
  apply pos_of_mul_pos_right _ (sq_nonneg x)
  have f := mul_pos (pow_pos hy 3) (sub_pos.mpr test)
  have g : 0 ≤ c*(y+2*x)*(y-x)^2 := by positivity
  linarith only [f,g]

theorem cubic {q : ℝ → ℝ} {a b e c d : ℝ} (f : Flat q)
    (l : a ≤ e) (h : e ≤ b) (ha : 0 < q a) (hb : 0 < q b) (he : 0 < q e)
    (hc : 0 ≤ c) (ta : c < d*(q a)^2*(1-a)) (tb : c < d*(q b)^2*(1-b)) :
    c < d*(q e)^2*(1-e) := by
  have p : Flat (fun x => (q e)^3*(d*(1-x))-c*(3*q e-2*q x)) :=
    Flat.sub (Flat.left (Flat.left (Flat.sub (Flat.const _) Flat.ident)))
      (Flat.left (Flat.sub (Flat.const _) (Flat.left f)))
  have A := tangent (u := d*(1-a)) hc ha he (by linarith only [ta])
  have B := tangent (u := d*(1-b)) hc hb he (by linarith only [tb])
  have g := p.positive l h A B
  apply (mul_lt_mul_iff_right₀ he).mp
  linarith only [g]

theorem cut_lt : cut < 1 := by norm_num [cut]

theorem Basic.normCap (p : Basic a) (u : Test a v) : 0 < a.normCap := by
  have h := p.size u u.left.le (u.right.trans cut_lt)
  exact div_pos (mul_pos (pow_pos (pow_pos p.B1 2) 2) h)
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (pow_pos (pow_pos p.b0 2) 2)) (add_pos u.c0 h))

theorem Test.product (u : Test a v) (p : Basic a) {e : ℝ} (l : a.start ≤ e)
    (h : e ≤ cut) :
    ((1-a.B)/a.F)^2*a.normCap < 4*a.charge*v.prod*(a.q e)^2*(1-e) := by
  have t := p.q u.left.le
  exact cubic (flat_q a) l h t (p.q (u.left.le.trans u.right.le)) (p.q (u.left.le.trans l))
    (mul_nonneg (sq_nonneg _) (p.normCap u).le)
    (sub_pos.mp u.beginPrice.2.2) (sub_pos.mp u.endPrice.2.2)

#print axioms tangent
#print axioms cubic
#print axioms Basic.normCap
#print axioms Test.product
end
end Erdos1020.Slice.Ordered.Sections
