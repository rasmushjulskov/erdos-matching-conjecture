import Erdos1020General.LinkPriceFluctuation

/-! Add the two square roots, the two terms from the free section
and the through-label charges. -/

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
variable {l K k₀ a₀ δ χ C V N Δ : ℝ}

namespace Account
variable (s : Account z b c u d f e P l K k₀ a₀)
include s

theorem second :
    l*k₀*K*d.S*Real.sqrt (mass f e*P)*(1-mass f e*P/2) ≤
      mass f e*tangent P*(z.L*k₀)*d.kd*(1-z.h*P/2) := by
  have v := s.w.second_root s.p₀ s.p.mass0.le s.h₀ s.ka.le s.ku
  have t := mul_le_mul s.lk_le v (mul_nonneg (mul_nonneg s.ka.le s.w.s)
    (Real.sqrt_nonneg _)) s.slope
  have g := mul_le_mul t s.kept_le s.kept (mul_nonneg s.slope
    (mul_nonneg (mul_nonneg s.p.mass0.le (tangent0 s.p₀)) s.w.kd.le))
  linarith only [g]

theorem charged (hχ : K*χ ≤ f.d*d.extra P) :
    l*k₀*K*(mass f e*P)*f.rho*χ ≤ f.x*(mass f e*P)*(z.L*k₀)*d.extra P := by
  have g : K*χ/f.d ≤ d.extra P := (div_le_iff₀' s.p.dg).mpr hχ
  have j := mul_le_mul_of_nonneg_left g s.lk
  have v := mul_le_mul_of_nonneg_right s.lk_le (s.w.extra_pos s.p₀ s.p₁)
  have w := mul_le_mul_of_nonneg_left (j.trans v) (mul_nonneg s.p.g.x0.le s.pp)
  rw [s.p.eqρ]
  simp only [div_eq_mul_inv] at w ⊢
  linarith only [w]

set_option maxHeartbeats 1500000 in
theorem combined (c₀ : 0 ≤ C) (v₀ : 0 ≤ δ) (h : C ≤ d.Dh*mass f e+d.dc*δ)
    (v : V+f.x^2*C ≤ d.Th*mass f e+z.x2*d.dc*δ) :
    terms f.x f.rho l K k₀ a₀ (mass f e*P) V C d.J d.S (14/25) z.L₂ +
      mass f e*P*(z.L*k₀)*d.extra P ≤
      mass f e*fee z d P a₀ k₀+d.dc*(14/25*d.rc/2+reservePart z d)*δ := by
  have w := mul_le_mul_of_nonneg_left
    (s.w.first_root s.t s.p₀ s.p₁ s.p.mass0.le v₀ h) (by norm_num : (0:ℝ) ≤ 14/25)
  have j := mul_le_mul_of_nonneg_right s.keep (mul_nonneg s.pp s.w.j)
  have g := s.fluct c₀ v₀ h v
  have y := s.second
  unfold terms fee
  linarith only [w,j,g,y]

set_option maxHeartbeats 1500000 in
theorem bound (q : Δ ≤ z.al*(e-z.el)) (hχ : K*χ ≤ f.d*d.extra P)
    (c₀ : 0 ≤ C) (v₀ : 0 ≤ δ) (h : C ≤ d.Dh*mass f e+d.dc*δ)
    (v : V+f.x^2*C ≤ d.Th*mass f e+z.x2*d.dc*δ) :
    costs f.x f.rho l K k₀ Δ a₀ (mass f e*P) V C d.J d.S (14/25) z.L₂ χ δ ≤
      (1-f.xi)*f.b*δ+mass f e*(c.d+P*c.m)*(e-z.el)+mass f e*z.X*fee z d P a₀ k₀ := by
  have t := mul_le_mul_of_nonneg_left (s.combined c₀ v₀ h v) s.p.g.x0.le
  have i := mul_le_mul_of_nonneg_right s.p.x (mul_nonneg s.p.mass0.le s.fee_pos)
  unfold costs
  linarith only [t,i,s.absorb v₀,s.shift q,s.charged hχ]

theorem trivial (v₀ : 0 ≤ δ) : 0 ≤
    (1-f.xi)*f.b*δ+mass f e*(c.d+P*c.m)*(e-z.el)+mass f e*z.X*fee z d P a₀ k₀ := by
  have y := add_nonneg s.test.dp.le (mul_nonneg s.p₀ s.test.mp.le)
  exact add_nonneg (add_nonneg (mul_nonneg (mul_pos s.p.xi1 s.p.g.b0).le v₀)
    (mul_nonneg (mul_nonneg s.p.mass0.le y) (sub_nonneg.mpr s.p.l)))
    (mul_nonneg (mul_pos s.p.mass0 s.p.Xp).le s.fee_pos)

end Account
#print axioms Account.combined
#print axioms Account.bound
#print axioms Account.trivial
end Erdos1020.Slice.LinkPrice
