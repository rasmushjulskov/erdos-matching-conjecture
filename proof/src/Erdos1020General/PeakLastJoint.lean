import Erdos1020General.PeakLastAccount

/-! The errors linear in the residual, the two square roots and the
through-label charges for the same polygon. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice.Near
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}
variable {b : Fees ℝ} {c : LineData ℝ} {P : ℝ} {u : Tariff ℝ} {d : Burden ℝ}
variable {l K k₀ a₀ δ χ C V N Δ : ℝ}

namespace Account
variable (s : Account z b c u d f e P l K k₀ a₀)
include s

theorem noise_part (c₀ : 0 ≤ C) (hd : 0 ≤ δ) (h : C ≤ d.Dh*mass f e+d.dc*δ) :
    f.x*k₀*noiseRate l*C ≤
      z.X*(z.L*k₀)*z.lip*(d.Dh*mass f e)+z.X*d.kv*z.lip*(d.dc*δ) := by
  have y := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left s.rate (mul_nonneg s.p.g.x0.le s.k)) c₀
  have i := mul_le_mul_of_nonneg_right (mul_le_mul s.p.x s.lk_le s.lk s.p.Xp.le) s.lip
  have j := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg s.p.g.x0.le s.lk) s.lip)
  have w := mul_le_mul_of_nonneg_right i (c₀.trans h)
  have g : z.X*(z.L*k₀)*z.lip*(d.dc*δ) ≤ z.X*d.kv*z.lip*(d.dc*δ) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left s.kc s.p.Xp.le) s.lip) (mul_nonneg s.w.dc.le hd)
  linarith only [y,j,w,g]

theorem fluct_part (v₀ : 0 ≤ δ)
    (h : V+f.x^2*C ≤ d.Th*mass f e+z.x2*d.dc*δ) :
    l*K*k₀*f.rho*(V+f.x^2*C) ≤
      z.X*(z.L*k₀)*(z.K/z.d)*(d.Th*mass f e)+z.X*d.kv*(z.K/z.d)*(z.x2*d.dc*δ) := by
  have g := div_le_div₀ s.Kp.le s.ku s.p.d0 s.p.d
  have j := div_pos s.ka s.p.dg
  have i := mul_le_mul (mul_le_mul s.p.x s.lk_le s.lk s.p.Xp.le) g j.le (mul_nonneg s.p.Xp.le s.slope)
  have y := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg s.p.g.x0.le s.lk) j.le)
  have u := mul_nonneg (mul_nonneg ((sq_nonneg _).trans s.p.x2) s.w.dc.le) v₀
  have w := mul_le_mul_of_nonneg_right i (add_nonneg (mul_nonneg s.w.th.le s.p.mass0.le) u)
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left s.kc s.p.Xp.le) (j.le.trans g)) u
  rw [s.p.eqρ]
  simp only [div_eq_mul_inv] at a w y ⊢
  linarith only [a,w,y]

theorem fluct (c₀ : 0 ≤ C) (v₀ : 0 ≤ δ) (h : C ≤ d.Dh*mass f e+d.dc*δ)
    (v : V+f.x^2*C ≤ d.Th*mass f e+z.x2*d.dc*δ) :
    f.x*k₀*noiseRate l*C+l*K*k₀*f.rho*(V+f.x^2*C) ≤
      mass f e*(z.L*k₀)*d.ke+d.dc*reservePart z d*δ := by
  have y := mul_le_mul_of_nonneg_left s.w.extra (mul_nonneg s.p.mass0.le s.slope)
  have a := s.noise_part c₀ v₀ h
  have j := s.fluct_part v₀ v
  unfold reservePart
  simp only [div_eq_mul_inv] at y j ⊢
  linarith only [a,y,j]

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
  have y := add_nonneg s.dp.le (mul_nonneg s.p₀ s.mp.le)
  exact add_nonneg (add_nonneg (mul_nonneg (mul_pos s.p.xi1 s.p.g.b0).le v₀)
    (mul_nonneg (mul_nonneg s.p.mass0.le y) (sub_nonneg.mpr s.p.l)))
    (mul_nonneg (mul_pos s.p.mass0 s.p.Xp).le s.fee_pos)

end Account

#print axioms Account.fluct
#print axioms Account.bound
#print axioms Account.trivial
end Erdos1020.Slice.LinkPrice.Near
