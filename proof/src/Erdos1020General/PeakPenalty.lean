import Erdos1020General.PeakQuota

/-! Bound the error after division by the first energy. The square-root cross term uses the same energy twice. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {a : Bid ℝ} {w : Fin n}

namespace Trial
variable (v : Trial i m r g z b a M T G H w)
include v

theorem radius0 : 0 ≤ radius m r G H :=
  mul_nonneg v.d.p.band.x.le (Real.sqrt_nonneg _)
theorem penalty0 : 0 ≤ penalty m r G H :=
  mul_nonneg (add_nonneg (by norm_num) v.d.p.band.x.le) v.radius0

theorem penalty2 : penalty m r G H ^ 2 ≤ a.r^2*energy m r G H := by
  have x := v.d.p.band.x
  have xx := v.d.p.band.xmax
  have h := mul_le_mul (pow_le_pow_left₀ (add_nonneg (by norm_num : (0:ℝ) ≤ 1061/1000) x.le)
    (add_le_add_right xx _) 2) (pow_le_pow_left₀ x.le xx 2) (sq_nonneg _) (sq_nonneg _)
  rw [penalty,mul_pow, radius_sq v.d.q.f G H w,← mul_assoc]
  have k := mul_le_mul h v.cost (cost_nn v.d.q.f G H w)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply k.trans
  have g := mul_le_mul_of_nonneg_right v.p.rt v.d.u0.le
  apply le_trans _ (mul_le_mul_of_nonneg_left v.h (sq_nonneg a.r))
  simpa only [mul_assoc] using g

theorem cross {t : ℝ} (p : 0 ≤ t) (u : t ≤ b.S-shift m r G H w) :
    penalty m r G H*Real.sqrt (a.G*energy m r G H*t) ≤
      a.r*Real.sqrt (a.G*(b.S-shift m r G H w))*energy m r G H := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg v.p.rp.le
    (Real.sqrt_nonneg _)) v.d.v.le)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg v.q0.le p),
    Real.sq_sqrt (mul_nonneg v.p.Gp.le v.e0)]
  apply le_trans (mul_le_mul v.penalty2
    (mul_le_mul_of_nonneg_left u v.q0.le) (mul_nonneg v.q0.le p)
    (mul_nonneg (sq_nonneg _) v.d.v.le))
  exact le_of_eq (by ring)

theorem high_bound :
    (2*Real.sqrt (upperDebit m r*(a.G*energy m r G H))+center m r w G H) *
      (offer m r w G H-noise m r w G H) ≤
     (a.G*(b.S-shift m r G H w)+2*a.r*Real.sqrt (a.G*(b.S-shift m r G H w))+a.r^2) *
       energy m r G H := by
  have q := v.d.q
  have h := pressure q.f (by have := q.hm; omega) q.o q.ls v.s0.le v.center_pos.le
    v.q0.le v.quota_bound
  apply h.trans
  have h₀ := sub_nonneg.mpr (ceiling_le q.f q.o w)
  have h₁ := sub_le_sub_right v.d.limit (shift m r G H w)
  have t := mul_le_mul_of_nonneg_left h₁ v.q0.le
  linarith only [v.cross h₀ h₁,t,v.penalty2]

end Trial

end Test

#print axioms Test.Trial.penalty2
#print axioms Test.Trial.high_bound
end Erdos1020.Slice.Traces.Peak
