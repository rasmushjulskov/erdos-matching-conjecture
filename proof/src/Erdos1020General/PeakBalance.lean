import Erdos1020General.PeakRisk

/-! Combine the corrected label with both density weights before bounding the drift. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

def lift0 (n m r : ℕ) := Ordered.Sections.R r*(1+lo r (n-r))
def lift1 (n m r : ℕ) := lift0 n m r*(1+premium m r)

private theorem paired {x t u e l h z k j p : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hj : 0 ≤ j) (hl : 0 ≤ l) (ut : l ≤ u+t*e) (uw : t ≤ h)
    (hp : 0 ≤ p) (dr : x*z ≤ p) {d : ℝ} (red : p*e*u-x*j*u ≤ d)
    (K : k ≤ z*l-h*j) : x*k*u ≤ p*u^2+t*d := by
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K hx) hu
  have w := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right dr hl).trans (mul_le_mul_of_nonneg_left ut
      hp)) hu
  have y := mul_le_mul_of_nonneg_right uw (mul_nonneg (mul_nonneg hx hj) hu)
  linarith only [g,w,y,mul_le_mul_of_nonneg_left red ht]

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {a : Bid ℝ} {w : Fin n}

namespace Trial
variable (v : Trial i m r g z b a M T G H w)
include v


theorem left₀ : g.R ≤ lift0 n m r := v.d.p.band.lower.trans
  (le_mul_of_one_le_right v.d.p.band.R0.le (le_add_of_nonneg_right (lo_nonneg ..)))
theorem lp : 0 < lift0 n m r := v.d.p.band.e.rp.trans_le v.left₀
theorem left₁ : g.R ≤ lift1 n m r :=
  v.left₀.trans (le_mul_of_one_le_right v.lp.le
    (le_add_of_nonneg_right (premium_nn v.d.q.f.hm v.d.q.f.hr)))
theorem right : lift1 n m r ≤ g.U*(1+1/96*g.c)*(1+(1/96)^2) := by
  have t := mul_le_mul v.d.p.band.upper (add_le_add_right v.d.c1 1)
    (add_nonneg zero_le_one (lo_nonneg ..)) v.d.p.band.U0.le
  exact mul_le_mul t (add_le_add_right v.d.p.cap 1)
    (add_nonneg zero_le_one (premium_nn v.d.q.f.hm v.d.q.f.hr)) (v.lp.le.trans t)

theorem together :
    xParam m*a.K*(1-excess r G H) ≤
      zeta n m r*(1-excess r G H)^2 + lift1 n m r*adjustment m r G H :=
  paired v.d.p.band.x.le (v.d.p.band.e.rp.le.trans v.left₁) v.d.u0.le
    v.u.jp v.norm_pos (v.sums v.left₁) v.right (zeta_nn v.d.q.f)
    (v.d.p.drift_low v.d.q.f) v.reduction v.u.Kl

theorem credit :
    lowWeight (m+1) r * (lift0 n m r*energy m r G H+
      (xParam m*a.K - (1+lift0 n m r*rate n r)*shift m r G H w)*(1-excess r G H)) ≤
      offer m r w G H := by
  have roll : lowWeight (m+1) r * lift1 n m r = lift0 n m r*lowWeight m r := by
    have t := v.d.b0
    rw [lift1,premium]
    field_simp
    <;> ring
  have k := mul_le_mul_of_nonneg_left v.together v.d.b0.le
  have h := congrArg (· * adjustment m r G H) roll
  rw [offer,center,reward_eq v.d.q.f v.d.q.o,absent,← show lift0 n m r =
    Ordered.Sections.R r*(1+lo r (n-r)) from rfl]
  linarith only [k,h]

end Trial

end Test

#print axioms Test.Trial.together
#print axioms Test.Trial.credit
end Erdos1020.Slice.Traces.Peak
