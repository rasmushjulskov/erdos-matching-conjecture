import Erdos1020General.LinkPriceAccount

/-! The two errors linear in the residual are bounded together.
The part proportional to the variance deficit uses the slope cap. -/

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

end Account
#print axioms Account.noise_part
#print axioms Account.fluct_part
#print axioms Account.fluct
end Erdos1020.Slice.LinkPrice
