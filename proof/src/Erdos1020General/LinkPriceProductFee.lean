import Erdos1020General.SectionVerdict
import Erdos1020General.LinkPriceLower

/-! The product contribution can be charged against the same square
that occurs in the retained expectation. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces.Pencil.Calc
attribute [local instance] reals
variable {f : Factors ℝ} {e : ℝ}

theorem norm_price {C K b A Z J u q θ p : ℝ} (hb : 0 < b) (hj : 0 ≤ J)
    (hc : 0 ≤ C) (hk : 0 < K)
    (norm : 4*b^4*(C+K)*Z^2 ≤ A^4*K*J)
    (budget : b*(A/b)^4 ≤ 16*θ*(1+C/K)*q^2*u*p) :
    b*Z^2 ≤ 4*θ*q^2*u*p*J := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*b^4*(C+K))).mp
  have t := mul_le_mul_of_nonneg_right budget (by positivity : 0 ≤ b^4*K*J)
  have ex : b*(A/b)^4*(b^4*K*J) = b*(A^4*K*J) := by field_simp
  have ey : 16*θ*(1+C/K)*q^2*u*p*(b^4*K*J) =
      4*b^4*(C+K)*(4*θ*q^2*u*p*J) := by field_simp; ring
  rw [ex,ey] at t
  exact le_trans (by ring_nf; exact le_rfl) ((mul_le_mul_of_nonneg_left norm hb.le).trans t)

theorem product_fee {A F J Z b θ q u p L : ℝ}
    (hF : 1 ≤ F) (hb : 0 < b) (hj : 0 ≤ J) (hq : 0 < q)
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hL : 0 ≤ L)
    (hl : θ*A^2/b ≤ L) (test : b*Z^2 ≤ 4*θ*q^2*u*p*J) :
    -(q*L*J+q*u*p) ≤ A/F*Z := by
  have hf : 0 < F := by linarith
  have a : (A/F*Z)^2 ≤ (A*Z)^2 := by
    rw [div_mul_eq_mul_div,div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ hF)
  have l := (div_le_iff₀ hb).mp hl
  have g : (A*Z)^2 ≤ 4*q^2*L*u*p*J := by
    apply (mul_le_mul_iff_right₀ hb).mp
    linarith only [mul_le_mul_of_nonneg_left test (sq_nonneg A),
      mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ 4*q^2*u*p*J)]
  have w : (A/F*Z)^2 ≤ (q*L*J+q*u*p)^2 :=
    a.trans (g.trans (by linarith only [sq_nonneg (q*L*J-q*u*p)]))
  exact (abs_le.mp ((sq_le_sq.mp w).trans_eq (abs_of_nonneg (by positivity)))).1

theorem charge_bounds (d : Basic f) (th : 0 < f.theta) (xi : 2*f.xi ≤ 1) :
    0 < f.charge ∧ f.theta*(1-f.B)^2/f.b ≤ f.charge ∧
    ∀ J, bill f J = (1-f.xi)*(f.x*f.charge*J) := by
  have i : 0 ≤ f.xi := d.xi.symm ▸ mul_nonneg d.x0.le th.le
  have j : 0 < 1-f.xi := by linarith only [xi]
  have c := sub_pos.mpr d.c1
  have b := d.b0
  have g := d.B1
  have z : f.charge = f.theta*(1-f.B)^2/(f.b*(1-f.c)*(1-f.xi)) := rfl
  rw [z]
  refine ⟨by positivity,div_le_div₀ (by positivity) le_rfl (by positivity) ?_,?_⟩
  · exact (mul_le_of_le_one_right (by positivity) (sub_le_self 1 i)).trans
      (mul_le_of_le_one_right b.le (sub_le_self 1 d.c0.le))
  intro J
  rw [bill,d.xi]
  rw [d.xi] at j
  field_simp

#print axioms norm_price
#print axioms product_fee
#print axioms charge_bounds
end Erdos1020.Slice.LinkPrice
