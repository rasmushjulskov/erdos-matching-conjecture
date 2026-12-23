import Erdos1020General.LinkPriceMeanBound

/-! The ordinary floor suffices above the crossover. At rank three
the crossover equals the left endpoint. -/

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
variable {a₁ : ℝ}

structure CheckedStart (z : Axis ℝ) (c : LineData ℝ) (u : ℝ) : Prop where
  first : z.x2 ≤ z.al₀*z.el
  lo : z.el ≤ u
  test : 0 < c.base z u+z.floor u 0-c.mu+c.m*(u-z.el)

open scoped Arithmetic in
def checkCheckedStart (z : Axis Wire) (c : LineData Wire) (u : Wire) : Check :=
  (z.x2 ≤ₒ z.al₀*z.el) &&ₒ
  (z.el ≤ₒ u) &&ₒ
  (0 <ₒ c.base z u+z.floor u 0-c.mu+c.m*(u-z.el))

set_option maxHeartbeats 1500000 in
theorem CheckedStart.sound (z : Axis Wire) (c : LineData Wire) (u : Wire)
    (a : (checkCheckedStart z c u).claim) : CheckedStart z.read c.read u.value := by
  obtain ⟨h0,h1,h2⟩ := a
  exact ⟨h0,h1,h2⟩

def floorPrice (f : Factors ℝ) (e t : ℝ) :=
  f.d/f.b*((1-f.B)-off f e t)

namespace Window
variable (p : Window z f e)
include p

theorem floor_eq (P : ℝ) :
    floorPrice f e (mass f e*P) =
    f.d*(ratio f*e-excessB f)-f.d*f.x*f.R*ratio f*(1-e)*(1-P) := by
  have b := p.g.b0
  unfold floorPrice off mass ratio excessB
  rw [p.eqF]
  field_simp
  ring

theorem floor (start : z.x2 ≤ z.al₀*z.el) (p₁ : P ≤ 1) :
    z.floor e P ≤ floorPrice f e (mass f e*P) := by
  rw [p.floor_eq,Axis.floor]
  have v := sub_le_sub (mul_le_mul_of_nonneg_right p.alL p.g.e0) p.emax
  have g : 0 ≤ z.al₀*e-z.x2 := sub_nonneg.mpr (start.trans
    (mul_le_mul_of_nonneg_left p.l p.al0.le))
  have w := (mul_le_of_le_one_left p.g.x0.le p.du).trans p.x
  have y := mul_le_mul w p.Rhi p.R0.le p.Xp.le
  have t := mul_le_mul y p.alH p.a0R.le (mul_pos p.Xp p.Up).le
  exact sub_le_sub (mul_le_mul p.d v g p.dg.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t p.ulo.le) (sub_nonneg.mpr p₁))

theorem floor_increase (l : a₁ ≤ e) (h : 0 ≤ P) :
    z.floor a₁ 0 ≤ z.floor e P := by
  have d := mul_le_mul_of_nonneg_left l p.al0.le
  have c := mul_le_mul_of_nonneg_left (sub_le_sub_left l 1)
    (mul_pos (mul_pos p.Xp p.Up) p.alpha).le
  have a := mul_nonneg (mul_pos (mul_pos (mul_pos p.Xp p.Up) p.alpha) p.ulo).le h
  unfold Axis.floor
  linarith only [mul_le_mul_of_nonneg_left d p.d0.le,c,a]

end Window

theorem CheckedStart.exclude (u : CheckedStart z c a₁) (d : CheckedLine z b c)
    (p : Window z f e) (p₀ : 0 ≤ P) (p₁ : P ≤ 1) (high : a₁ ≤ e) :
    0 < c.base z e+P*(z.floor e P-c.ask z e P) := by
  have h := p.floor_increase high p₀
  have r := mul_nonneg (mul_pos p.Xp d.tp).le p₀
  have v := mul_le_mul_of_nonneg_left high d.mp.le
  have w := mul_le_mul_of_nonneg_left high d.dp.le
  have b₁ : 0 < c.base z e+z.floor e P-c.ask z e P := by
    have t := u.test
    unfold LineData.base at t ⊢
    unfold LineData.ask
    linarith only [t,h,r,v,w]
  have l := d.positive p.l
  have y := mul_le_of_le_one_right l.le p₁
  rcases p₀.eq_or_lt with k|k
  · rw [← k,zero_mul,add_zero]
    exact l
  linarith only [mul_pos k b₁,y]

#print axioms CheckedStart.sound
#print axioms Window.floor
#print axioms CheckedStart.exclude
end Erdos1020.Slice.LinkPrice
