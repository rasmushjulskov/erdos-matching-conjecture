import Erdos1020General.SectionRoof

/-! Use the free parameter in the mixed estimate at a prescribed rational
slope. The remaining comparison in the gap is affine. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem price_real {c d b B p z t e u y H D P : ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    (ht : 0 < t) (hb : 0 < b) (hB : 0 < B) (hP : 0 ≤ P) (hD : D ≤ u*H)
    (h : 2*(d*b*t)*(b*(1+c)*y + c*(B*u*p-(B-b)*e*u-b*(P-e*(-z*u)))) ≤
      (d*b*t)^2*(u*(e-p))+d^2*(b^2*D)) :
    B*y ≤ u*(B/(1+c) * (d*(t*(e-p)+H/t)/2 + c*((z+(B-b)/b)*e-B/b*p))) + B*P := by
  let L := d*(t*(e-p)+H/t)/2 + c*((z+(B-b)/b)*e-B/b*p)
  have hc' : 0 < 1+c := by positivity
  have a : 0 < 2*d*b^2*t := by positivity
  have q : 2*d*b^2*t*(u*L) =
      (d*b*t)^2*(u*(e-p))+d^2*(b^2*(u*H)) -
      2*(d*b*t)*c*(B*u*p-(B-b)*e*u-b*(e*z*u)) := by
    unfold L
    field_simp
    ring
  have g : (1+c)*(y-P) ≤ u*L := by
    apply (mul_le_mul_iff_right₀ a).mp
    rw [q]
    have w := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ d^2*b^2)
    linarith only [h,w,mul_nonneg a.le hP]
  have f := mul_le_mul_of_nonneg_left g (div_pos hB hc').le
  calc
    B*y = B/(1+c)*((1+c)*(y-P)) + B*P := by field_simp; ring
    _ ≤ B/(1+c)*(u*L) + B*P := by gcongr
    _ = _ := by change _ = u*(B/(1+c)*L) + B*P; ring

theorem Basic.low (d : Basic a) : 0 ≤ a.halfLow :=
  (div_pos (mul_pos d.c0 (sub_pos.mpr d.x1)) (by norm_num : (0:ℝ) < 2)).le

theorem Basic.high (d : Basic a) : 0 < a.halfHigh :=
  div_pos (mul_pos d.c0 (add_pos one_pos d.x0)) (by norm_num : (0:ℝ) < 2)

theorem Necessary.price (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) :
    let a := actual n k r
    a.B*s.vj ≤ (1-s.e)*a.price v s.e + a.B*s.p := by
  intro a
  have f := t.mixed (a.halfHigh*a.b*v.t) (mul_pos (mul_pos d.high d.b0) u.t).le
  rw [slack_eq] at f
  exact price_real (p := a.pi s.e) (z := a.zeta) d.low d.high u.t d.b0 d.B0
    t.p0 (t.roof d u).le f

#print axioms price_real
#print axioms Basic.low
#print axioms Basic.high
#print axioms Necessary.price
end
end Erdos1020.Slice.Ordered.Sections
