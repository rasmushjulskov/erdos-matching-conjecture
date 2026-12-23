import Erdos1020General.LinkPriceTariff
import Erdos1020General.LinkPriceThrough

/-! The translation pays for the actual negative mean on the last row.
The missing fraction of the translation is recovered from the finite
factor in the through-label bound. -/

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

namespace GoodTariff
variable (t : GoodTariff z b u) (p : Window z f e)
include t

theorem shift_price (p₀ : 0 ≤ P) (p₁ : P ≤ 1) : z.shift z.el P ≤ u.q P := by
  have g := mul_le_mul_of_nonneg_right t.qo (sub_nonneg.mpr p₁)
  have h := mul_le_mul_of_nonneg_right t.qi p₀
  unfold Tariff.q blend
  unfold Axis.shift at g h ⊢
  linarith only [g,h]

theorem floor_left (p₀ : 0 ≤ P) (p₁ : P ≤ 1) : u.floor P ≤ z.floor z.el P := by
  have g := mul_le_mul_of_nonneg_right t.zo (sub_nonneg.mpr p₁)
  have h := mul_le_mul_of_nonneg_right t.zi p₀
  unfold Tariff.floor blend
  unfold Axis.floor at g h ⊢
  linarith only [g,h]

include p

theorem floor (p₀ : 0 ≤ P) (p₁ : P ≤ 1) : u.floor P ≤ z.floor e P := by
  apply (t.floor_left p₀ p₁).trans
  unfold Axis.floor
  have n := sub_nonneg.mpr p₁
  exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (mul_le_mul_of_nonneg_left p.l p.al0.le) _) p.d0.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.uhi
      (mul_pos (mul_pos p.Xp p.Up) p.alpha).le) n)

theorem shift_bound (p₀ : 0 ≤ P) (p₁ : P ≤ 1) :
    z.shift e P ≤ u.q P+z.al*(e-z.el) := by
  have h := t.shift_price p₀ p₁
  have g := add_nonneg (mul_nonneg (mul_pos p.Up p.app).le (sub_nonneg.mpr p₁))
    (mul_nonneg (mul_pos p.Xp p.drift).le p₀)
  unfold Axis.shift at h ⊢
  have w := mul_le_mul_of_nonneg_right p.uhi g
  unfold Axis.u at w
  linarith only [h,w]

theorem marked_gain :
    f.R*(1-f.b)*((f.B*f.F-f.x)/f.b) ≤ z.U*z.ap-f.x*z.Z := by
  have n : 0 ≤ z.al₀+z.Y-z.X*z.Z*z.F :=
    nonneg_of_mul_nonneg_right (p.drift.le.trans t.budget) (mul_pos p.Rp p.a0)
  have h := mul_le_mul (mul_le_mul p.Rlo p.aL p.a0.le p.R0.le)
    (sub_le_sub_right (add_le_add p.alL p.ylo) (z.X*z.Z*z.F)) n (mul_pos p.R0 p.g.b1).le
  have d := mul_le_mul_of_nonneg_left (t.budget.trans h) p.g.x0.le
  have w := mul_le_mul p.epsZ p.F p.g.F.le
    (mul_pos p.g.x0 (mul_pos p.Xp p.drift)).le
  have q := mul_le_mul_of_nonneg_left w (mul_pos p.R0 p.g.b1).le
  have v := mul_le_mul p.Rhi p.aH p.g.b1.le p.Up.le
  have f₁ : (f.B*f.F-f.x)/f.b = 1-f.x*(ratio f+f.y)+excessB f*f.F := by
    have g := p.g.b0
    rw [p.eqF,p.eqR]
    unfold ratio excessB
    field_simp
    ring
  rw [f₁]
  linarith only [q,v,d]

theorem last_shift (p₀ : 0 ≤ P) (p₁ : P ≤ 1) :
    qMax f e (mass f e*P)+f.zeta*(1-e) ≤ z.shift e P := by
  have h := mul_le_mul_of_nonneg_right (t.marked_gain p)
    (mul_nonneg p.ulo.le (sub_nonneg.mpr p₁))
  have g := mul_le_mul_of_nonneg_right p.zhi p.ulo.le
  have y := mul_le_mul_of_nonneg_right p.x (mul_nonneg (mul_pos p.drift p.ulo).le p₀)
  have l := mul_le_mul_of_nonneg_right p.alphaA p.g.e0
  unfold Axis.shift qMax mass
  simp only [div_eq_mul_inv] at h l ⊢
  linarith only [h,g,y,l]

theorem last_bound (p₀ : 0 ≤ P) (p₁ : P ≤ 1) (h : e ≤ 27/100) :
    qMax f e (mass f e*P) ≤ z.qBound (27/100) P := by
  have g := mul_le_mul_of_nonneg_right
    ((t.marked_gain p).trans (sub_le_self _ (mul_pos p.g.x0 p.drift).le))
    (mul_nonneg p.ulo.le (sub_nonneg.mpr p₁))
  have l := mul_le_mul_of_nonneg_right p.alphaA p.g.e0
  have s := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (mul_pos p.Up p.app).le (sub_le_self 1 p₀)).trans
      (p.a2.le.trans p.alw)) (sub_nonneg.mpr h)
  unfold qMax mass Axis.qBound
  simp only [div_eq_mul_inv] at g l ⊢
  linarith only [g,l,s]

end GoodTariff

#print axioms GoodTariff.floor
#print axioms GoodTariff.marked_gain
#print axioms GoodTariff.last_shift
#print axioms GoodTariff.last_bound
end Erdos1020.Slice.LinkPrice
