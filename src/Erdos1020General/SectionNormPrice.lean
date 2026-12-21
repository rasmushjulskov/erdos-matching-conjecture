import Erdos1020General.SectionMixedPrice

/-! Apply the squared norm estimate with its largest allowed coefficient.
The product price then pays for the mixed term by a single square. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc
noncomputable section
attribute [local instance] reals
variable {n k r : ℕ} {a : Factors ℝ} {v : Advice ℝ} {s : Numbers}

theorem norm_real {C K L b A Z J : ℝ} (hc : 0 < C) (hk : 0 < K) (kl : K ≤ L)
    (hb : 0 < b) (hj : 0 ≤ J) (test : 4*b^4*(C+K)*Z^2 ≤ A^4*K*J) :
    Z^2 ≤ A^4*L/(4*b^4*(C+L))*J := by
  have hl := hk.trans_le kl
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (add_pos hc hk)).mp
  have u := mul_le_mul_of_nonneg_left test (add_pos hc hl).le
  have w := mul_le_mul_of_nonneg_left kl (by positivity : 0 ≤ A^4*C*J)
  linarith only [u,w]

theorem Necessary.norm_limit (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) :
    s.jz^2 ≤ (actual n k r).normCap*s.j2 := by
  let a := actual n k r
  have h := d.size u (u.left.le.trans t.normal) t.open_end
  have up : a.size s.e ≤ a.size a.start := by
    change (1-a.b)*(1-s.e)+a.C*s.e ≤ (1-a.b)*(1-a.start)+a.C*a.start
    have f : 0 ≤ (1-a.b-a.C)*(s.e-a.start) :=
      mul_nonneg (sub_nonneg.mpr u.c1.le) (sub_nonneg.mpr t.normal)
    linarith only [f]
  have z := norm_real (A := 1-a.B) u.c0 h up d.b0 t.j0 (t.norm u.c0.le h)
  change s.jz^2 ≤ ((1-a.B)^2)^2*a.size a.start /
      (4*(a.b^2)^2*(a.C+a.size a.start))*s.j2
  rw [← pow_mul,← pow_mul]
  exact z

theorem product_real {A N J Z C q p u : ℝ} (hJ : 0 ≤ J) (hC : 0 < C)
    (hq : 0 < q) (hp : 0 < p) (hu : 0 < u) (norm : Z^2 ≤ N*J)
    (test : A^2*N < 4*C*p*q^2*u) :
    -(q*C*J+q*u*p) ≤ A*Z := by
  have a := mul_le_mul_of_nonneg_left norm (sq_nonneg A)
  have b := mul_le_mul_of_nonneg_right test.le hJ
  have h : (A*Z)^2 ≤ (q*C*J+q*u*p)^2 := by
    linarith only [a,b,sq_nonneg (q*C*J-q*u*p)]
  have g : |A*Z| ≤ q*C*J+q*u*p :=
    (sq_le_sq.mp h).trans_eq (abs_of_nonneg (by positivity))
  exact (abs_le.mp g).1

theorem Necessary.product (t : Necessary n k r s) (d : Basic (actual n k r))
    (u : Test (actual n k r) v) :
    let a := actual n k r
    let q := a.q s.e;
    -(q*a.charge*s.j2 + q*(1-s.e)*v.prod) ≤ (1-a.B)/a.F*s.jz := by
  intro a q
  exact product_real t.j0 (d.charge u) (d.q (u.left.le.trans t.normal)) u.prod
    (sub_pos.mpr t.open_end) (t.norm_limit d u) (u.product d t.normal (t.below d u).le)

#print axioms norm_real
#print axioms Necessary.norm_limit
#print axioms product_real
#print axioms Necessary.product
end
end Erdos1020.Slice.Ordered.Sections
