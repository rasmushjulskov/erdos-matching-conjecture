import Erdos1020General.SectionFront

/-! Subtract the strict payment bound from the total variance and retain
the dependence on the gap. A positive remainder forces the gap below the cut. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem roof_real {u F T D b x E z m : ℝ} (hb : 0 < b) (hx : 0 < 1-x^2)
    (low : u*F < m) (cost : b^2*(T+D) ≤ E*u)
    (upper : m ≤ b*(T+x^2*D) - z*u) :
    D < u*((E/b - z - F)/(b*(1-x^2))) := by
  have v : b*(T+D) ≤ E/b*u := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    linarith only [cost]
  rw [← mul_div_assoc,lt_div_iff₀ (mul_pos hb hx)]
  linarith only [v,low,upper]

theorem Necessary.roof (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) :
    s.D < (1-s.e)*(actual n k r).top v s.e := by
  let a := actual n k r
  let E := a.b*(1-a.b)+(a.B-a.b)^2*s.e-a.B^2*a.pi s.e
  have f := t.front d u
  have low : (1-s.e)*a.base v s.e < s.m+(1-a.B)*s.p :=
    lt_of_le_of_lt (le_add_of_nonneg_right
      (mul_nonneg (mul_pos d.x0 (d.charge u)).le t.j0)) f
  have hx : 0 < 1-a.x^2 := by
    have z := mul_pos (sub_pos.mpr d.x1) (add_pos one_pos d.x0)
    change 0 < (1-a.x)*(1+a.x) at z
    linarith only [z]
  have high := t.total
  rw [slack_eq] at high
  have h : s.m+(1-a.B)*s.p ≤
      a.b*(s.v+a.x^2*s.D)-a.mu s.e*a.zeta*(1-s.e) := by
    change s.m+(1-a.B)*s.p ≤
      a.b*(s.v+a.x^2*s.D)+a.mu s.e*(-a.zeta*(1-s.e)) at high
    linarith only [high]
  exact roof_real (E := E) (T := s.v) d.b0 hx low t.variance h

theorem Necessary.below (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) : s.e < cut :=
  u.below t.open_end.le
    (pos_of_mul_pos_right (t.d0.trans_lt (t.roof d u)) (sub_nonneg.mpr t.open_end.le))

#print axioms roof_real
#print axioms Necessary.roof
#print axioms Necessary.below
end
end Erdos1020.Slice.Ordered.Sections
