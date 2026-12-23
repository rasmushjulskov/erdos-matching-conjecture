import Erdos1020General.SectionVerdict

/-! The mixed quadratic at its optimum, including zero variance.
The sign of the constant correction is retained. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces.Pencil.Calc
attribute [local instance] reals
variable {f : Factors ℝ} {e : ℝ}

theorem parabola {A B C L : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C) (h : A*B ≤ C^2)
    (test : ∀ t : ℝ, 0 ≤ t → 2*t*L ≤ t^2*A+B) : L ≤ C := by
  by_contra! w
  have lp := hc.trans_lt w
  rcases le_or_gt A 0 with an|ap
  · have l := test ((B+1)/L) (by positivity)
    have e : (B+1)/L*L = B+1 := div_mul_cancel₀ _ lp.ne'
    linarith only [hb,l,e,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((B+1)/L)) an]
  have z := mul_le_mul_of_nonneg_right (test (L/A) (by positivity)) ap.le
  have p : (L/A)*A = L := div_mul_cancel₀ _ ap.ne'
  have r : L^2 ≤ A*B := by
    calc
      _ = 2*(L/A)*L*A - (L/A)^2*A*A := by
        rw [show (L/A)^2*A*A = (L/A*A)^2 from by ring,p]
        field_simp
        ring
      _ ≤ _ := by linarith only [z]
  exact (not_lt.mpr (r.trans h)) (pow_lt_pow_left₀ w hc (by decide : 2 ≠ 0))

theorem mixed_optimum {c d b B p z e u y H D P : ℝ}
    (hc : 0 ≤ c) (hd : 0 < d) (hb : 0 < b) (hB : b ≤ B)
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hP : 0 ≤ P) (hD : 0 ≤ D) (hh : 0 ≤ H)
    (sq : (e-p)*D ≤ u*H^2)
    (test : ∀ t : ℝ, 0 ≤ t → 2*t*(b*(1+c)*y + c*(B*u*p-(B-b)*e*u-b*(P-e*(-z*u)))) ≤
      t^2*(u*(e-p))+d^2*(b^2*D)) :
    (1+c)*(y-P) ≤ u*(d*H+c*((z+(B-b)/b)*e-p)) := by
  have h := parabola (C := u*d*b*H) (by positivity) (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ u*d^2*b^2)]) test
  apply (mul_le_mul_iff_right₀ hb).mp
  have w : b*(u*(d*H+c*((z+(B-b)/b)*e-p))) =
      b*u*d*H + u*c*((b*z+B-b)*e-b*p) := by field_simp; ring
  rw [w]
  linarith only [h, mul_nonneg hb.le hP,
    mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hB) (mul_nonneg hu hp))]

def mixedBudget (f : Factors ℝ) (e H : ℝ) :=
  f.B*(f.halfHigh/(f.x*(1+f.halfLow))*H +
    f.halfLow/(f.x*(1+f.halfLow))*((f.zeta+(f.B-f.b)/f.b)*e-f.pi e))

theorem mixed_budget (d : Basic f) {y P u H : ℝ}
    (test : (1+f.halfLow)*(y-P) ≤
      u*(f.halfHigh*H+f.halfLow*((f.zeta+(f.B-f.b)/f.b)*e-f.pi e))) :
    f.B*y ≤ u*(f.x*mixedBudget f e H)+f.B*P := by
  have c := d.low
  have b := d.B0
  have x := d.x0
  have cp : 0 < 1+f.halfLow := by positivity
  apply (mul_le_mul_iff_right₀ cp).mp
  have eq : (1+f.halfLow)*(u*(f.x*mixedBudget f e H)) =
      f.B*(u*(f.halfHigh*H+f.halfLow*((f.zeta+(f.B-f.b)/f.b)*e-f.pi e))) := by
    unfold mixedBudget
    generalize (f.zeta+(f.B-f.b)/f.b)*e-f.pi e = v
    field_simp
  rw [mul_add _ (u*_ ),eq]
  linarith only [mul_le_mul_of_nonneg_left test b.le]

#print axioms parabola
#print axioms mixed_optimum
#print axioms mixed_budget
end Erdos1020.Slice.LinkPrice
