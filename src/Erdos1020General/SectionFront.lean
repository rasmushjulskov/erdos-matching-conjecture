import Erdos1020General.SectionTangent

/-! The quadratic test gives a strict lower bound on the two nonnegative
payments, with a credit for the squared norm. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

def Front (a : Factors ℝ) (v : Advice ℝ) (s : Numbers) :=
  (1-s.e)*a.base v s.e + a.x*a.charge*s.j2 < s.m+(1-a.B)*s.p

theorem Basic.scaled (d : Basic a) (u : Test a v) :
    (1-a.xi)*(a.x*a.charge) = a.xi*((1-a.B)^2/a.b)/(1-a.c) := by
  have p : 0 < 1-a.xi := by linarith only [u.bound]
  change (1-a.xi)*(a.x*(a.theta*(1-a.B)^2/(a.b*(1-a.c)*(1-a.xi)))) = _
  have b := d.b0
  have c := sub_pos.mpr d.c1
  field_simp
  rw [d.xi]

theorem front_real (d : Basic a) (u : Test a v) {i : ℝ} (p : 0 ≤ s.p)
    (e : s.e < 1) (strict : 0 < a.polar v s.e i i)
    (bound : a.d/a.b *((1-s.e)*a.sideCost v s.e i i) -
      a.xi*(-a.zeta*(1-s.e))*((1-a.b)*(1-s.e)-(1-a.B)*s.e) +
      a.xi*((1-a.B)^2/a.b)*((s.j2-a.c*(1-s.e)*(s.e-a.pi s.e))/(1-a.c)) ≤
      (1-a.xi)*s.m + a.xi*(1-a.B)*s.p) : Front a v s := by
  have z : 0 < 1-a.xi := by linarith only [u.bound]
  have h := mul_pos (sub_pos.mpr e) strict
  change 0 < (1-s.e)*(a.d/a.b*a.sideCost v s.e i i +
    a.xi*a.zeta*((1-a.b)*(1-s.e)-(1-a.B)*s.e) -
    a.xi*((1-a.B)^2/a.b)*(a.c*(s.e-a.pi s.e)/(1-a.c))-(1-a.xi)*a.base v s.e) at h
  have g := mul_nonneg (sub_nonneg.mpr u.bound.le) (mul_nonneg d.B1.le p)
  unfold Front
  apply (mul_lt_mul_iff_right₀ z).mp
  rw [mul_add,← mul_assoc (1-a.xi) (a.x*a.charge),d.scaled u]
  simp only [div_eq_mul_inv] at bound h ⊢
  linarith only [h,bound,g]

theorem Necessary.front (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) : Front (actual n k r) v s := by
  let a := actual n k r
  let h := densityH k r s.e
  have hh : 0 < h := mul_pos d.b1 (sub_pos.mpr t.open_end)
  let i := s.last / h
  have le : i ≤ 1 := (div_le_one hh).mpr t.last1
  have eq : s.last = (1-s.e)*((1-a.b)*i) := by
    rw [← mul_assoc,mul_comm (1-s.e)]
    exact (mul_div_cancel₀ _ hh.ne').symm
  have g := t.low v.w u.w0 u.w1
  unfold Lower at g
  dsimp only at g
  rw [eq,side_eq,slack_eq] at g
  exact front_real d u t.p0 t.open_end
    (u.diag t.normal t.open_end.le (div_nonneg t.last0 hh.le) le) g

theorem Front.both (f : Front a v s) (d : Basic a) (p : 0 ≤ s.p) :
    (1-s.e)*a.base v s.e + a.x*a.charge*s.j2 < s.m+s.p :=
  lt_of_lt_of_le f (add_le_add_right (mul_le_of_le_one_left p (sub_le_self _ d.B0.le)) _)

#print axioms Basic.scaled
#print axioms front_real
#print axioms Necessary.front
#print axioms Front.both
end
end Erdos1020.Slice.Ordered.Sections
