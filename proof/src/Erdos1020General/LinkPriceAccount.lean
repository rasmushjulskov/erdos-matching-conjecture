import Erdos1020General.LinkPriceRadicals
import Erdos1020General.LinkPricePriced

/-! Payment on one realized polygon. k₀ is the slope divided by
the price at the translated origin, before the multiplier l. -/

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

structure Account (z : Axis ℝ) (b : Fees ℝ) (c : LineData ℝ) (u : Tariff ℝ)
    (d : Burden ℝ) (f : Factors ℝ) (e P l K k₀ a₀ : ℝ) : Prop where
  p : Window z f e
  t : GoodTariff z b u
  w : GoodBurden z c u d
  test : CheckedLine z b c
  hp : e ≤ 27/100
  p₀ : 0 ≤ P
  p₁ : P ≤ 1
  la : z.l ≤ l
  lu : l ≤ z.L
  ka : 0 < K
  ku : K ≤ z.K
  k : 0 ≤ k₀
  kc : z.L*k₀ ≤ d.kv
  a : 0 ≤ a₀
  reserve : 0 ≤ 1-a₀*l*k₀
  rate : noiseRate l ≤ l*z.lip

def fee (z : Axis ℝ) (d : Burden ℝ) (P a k : ℝ) :=
  tangent P*(14/25*d.kc+z.L*k*d.kd*(1-z.h*P/2))+
    P*(d.J*(1-a*z.l*k)+z.L*k*d.extra P)+z.L*k*d.ke

def reservePart (z : Axis ℝ) (d : Burden ℝ) :=
  z.X*d.kv*(z.lip+z.K*z.x2/z.d)

namespace Account
variable (s : Account z b c u d f e P l K k₀ a₀)
include s

theorem lp : 0 < l := s.t.l.trans_le s.la
theorem Kp : 0 < z.K := s.ka.trans_le s.ku
theorem lk : 0 ≤ l*k₀ := mul_nonneg s.lp.le s.k
theorem lk_le : l*k₀ ≤ z.L*k₀ := mul_le_mul_of_nonneg_right s.lu s.k
theorem slope : 0 ≤ z.L*k₀ := s.lk.trans s.lk_le
theorem lip : 0 ≤ z.lip := by
  have v := sub_nonneg.mpr (s.t.lL.trans s.t.L)
  have g := s.t.l
  have h := s.t.L0
  unfold Axis.lip
  positivity
theorem h₀ : z.h ≤ mass f e := s.p.min_mass s.hp
theorem h₁ : mass f e ≤ 1 :=
  s.p.massU.trans ((mul_le_of_le_one_right s.p.app.le s.p.u1).trans s.p.ap1)
theorem pp : 0 ≤ mass f e*P := mul_nonneg s.p.mass0.le s.p₀
theorem pu : mass f e*P ≤ mass f e := mul_le_of_le_one_right s.p.mass0.le s.p₁
theorem kept : 0 ≤ 1-mass f e*P/2 := by linarith only [s.pu,s.h₁]
theorem kept_le : 1-mass f e*P/2 ≤ 1-z.h*P/2 := by
  linarith only [mul_le_mul_of_nonneg_right s.h₀ s.p₀]
theorem keep : 1-a₀*l*k₀ ≤ 1-a₀*z.l*k₀ :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.la s.a) s.k) _

theorem fee_pos : 0 ≤ fee z d P a₀ k₀ := by
  have h := mul_nonneg (mul_nonneg s.slope s.w.kd.le) (s.kept.trans s.kept_le)
  have g := mul_nonneg s.w.j (s.reserve.trans s.keep)
  have u := mul_nonneg s.slope (s.w.extra_pos s.p₀ s.p₁)
  exact add_nonneg (add_nonneg (mul_nonneg (tangent0 s.p₀)
    (add_nonneg (mul_nonneg (by norm_num) s.w.kc.le) h)) (mul_nonneg s.p₀ (add_nonneg g u)))
    (mul_nonneg s.slope s.w.ke)

theorem shift (q : Δ ≤ z.al*(e-z.el)) :
    mass f e*P*(14/25)^2*Δ ≤ mass f e*(c.d+P*c.m)*(e-z.el) := by
  have h := mul_le_mul_of_nonneg_left q (mul_nonneg s.pp (sq_nonneg ((14:ℝ)/25)))
  have g := mul_le_mul_of_nonneg_left s.w.drift.le s.p₀
  have v := mul_le_of_le_one_left s.test.dp.le s.p₁
  have b : P*(14/25)^2*z.al ≤ c.d+P*c.m := by linarith only [g,v]
  have y := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b
    (sub_nonneg.mpr s.p.l)) s.p.mass0.le
  linarith only [h,y]

theorem absorb (q : 0 ≤ δ) :
    l*k₀*K*(mass f e*P)*(1+f.rho)*δ+f.x*d.dc*(14/25*d.rc/2+reservePart z d)*δ ≤
      (1-f.xi)*f.b*δ := by
  have h := mul_le_mul (mul_le_mul (s.lk_le.trans s.kc) s.ku s.ka.le s.w.kv.le)
    (add_le_add_right s.p.rhoH 1) (add_nonneg zero_le_one
      (show 0 ≤ f.rho by rw [s.p.eqρ]; exact (div_pos s.p.g.x0 s.p.dg).le))
    (mul_pos s.w.kv s.Kp).le
  have g := mul_le_mul h (s.pu.trans s.p.massU) s.pp (mul_nonneg
    (mul_pos s.w.kv s.Kp).le (add_nonneg zero_le_one s.p.rho.le))
  have y := mul_le_mul (sub_le_sub_left s.p.xib 1) s.p.blo s.p.bp.le s.p.xi1.le
  have v := mul_le_mul_of_nonneg_left s.w.absorb.le s.p.g.x0.le
  have a : l*k₀*K*(mass f e*P)*(1+f.rho)+f.x*d.dc*(14/25*d.rc/2+reservePart z d) ≤
      (1-f.xi)*f.b := by
    unfold reservePart
    linarith only [s.w.cap,g,y,v,s.p.x]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right a q

end Account
#print axioms Account.fee_pos
#print axioms Account.shift
#print axioms Account.absorb
end Erdos1020.Slice.LinkPrice
