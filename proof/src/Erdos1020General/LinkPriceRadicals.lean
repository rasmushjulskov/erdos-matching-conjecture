import Erdos1020General.LinkPriceBurden

/-! A common linear upper bound for the two square roots.
No division by the density fraction is needed, including at zero. -/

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
variable {h δ C K : ℝ}

def tangent (P : ℝ) := (P+9/25)/(6/5)

theorem tangent0 (p₀ : 0 ≤ P) : 0 ≤ tangent P := by unfold tangent; positivity

theorem tangent_sq (P : ℝ) : P ≤ tangent P^2 := by
  unfold tangent
  linarith only [sq_nonneg (P-9/25)]

theorem tangent_ge (p₁ : P ≤ 1) : P ≤ tangent P := by
  unfold tangent
  linarith only [p₁]

theorem root_compare {x y k : ℝ} (x₀ : 0 ≤ x) (y₀ : 0 ≤ y)
    (h : k^2*x ≤ y^2) : k*Real.sqrt x ≤ y := by
  apply le_of_sq_le_sq _ y₀
  rw [mul_pow,Real.sq_sqrt x₀]
  exact h

namespace GoodBurden
variable (w : GoodBurden z c u d)
include w

theorem first_root (t : GoodTariff z b u) (p₀ : 0 ≤ P) (p₁ : P ≤ 1) (h₀ : 0 ≤ h)
    (δ₀ : 0 ≤ δ) (pay : C ≤ d.Dh*h+d.dc*δ) :
    Real.sqrt (h*P*(z.L₂*C)) ≤ h*tangent P*d.kc+d.dc*d.rc/2*δ := by
  have v := mul_le_mul w.kc2 (tangent_sq P) p₀ (sq_nonneg _)
  have f := mul_le_mul_of_nonneg_right v (sq_nonneg h)
  have g := mul_le_mul w.cross (tangent_ge p₁) p₀ (mul_nonneg w.kc.le w.rc)
  have y := mul_le_mul_of_nonneg_right g (mul_nonneg (mul_nonneg h₀ w.dc.le) δ₀)
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay t.sec) (mul_nonneg h₀ p₀)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg
    (mul_nonneg (mul_nonneg h₀ (tangent0 p₀)) w.kc.le)
    (mul_nonneg (div_nonneg (mul_nonneg w.dc.le w.rc) (by norm_num)) δ₀),?_⟩
  linarith only [a,f,y,sq_nonneg (d.dc*d.rc/2*δ)]

theorem second_root (p₀ : 0 ≤ P) (h₀ : 0 ≤ h) (hl : z.h ≤ h)
    (k₀ : 0 ≤ K) (ku : K ≤ z.K) :
    K*d.S*Real.sqrt (h*P) ≤ h*tangent P*d.kd := by
  have a := (pow_le_pow_left₀ (mul_nonneg k₀ w.s)
    (mul_le_mul_of_nonneg_right ku w.s) 2).trans
    (w.kd2.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _)))
  have v := mul_le_mul_of_nonneg_right (mul_le_mul a (tangent_sq P)
    p₀ (mul_nonneg (sq_nonneg _) h₀)) h₀
  exact root_compare (mul_nonneg h₀ p₀)
    (mul_nonneg (mul_nonneg h₀ (tangent0 p₀)) w.kd.le) (by linarith only [v])

end GoodBurden
#print axioms GoodBurden.first_root
#print axioms GoodBurden.second_root
end Erdos1020.Slice.LinkPrice
