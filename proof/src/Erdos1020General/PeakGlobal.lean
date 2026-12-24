import Erdos1020General.PeakCombine

/-! Normalize the global energy estimate before applying the caps on an interval. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ}

namespace Block
variable (d : Block i m r g z b M T G H)
include d

theorem price_pos : 0 < upperDebit m r := div_pos
  (up_pos d.q.f.hm (by have := d.q.f.hr; omega)) d.b0
theorem alpha_pos : 0 < g.a := d.price_pos.trans_le d.p.band.debit

theorem denom : offset n m r (excess r G H) ≤ 1+g.a*excess r G H + (1/96:ℝ)^2 := by
  have f := d.q.f
  have hr := f.hr
  have h := div_le_self (mul_nonneg (up_nonneg f.hm (by omega : 2 ≤ r)) d.e0)
    (le_add_of_nonneg_right (rate_pos (by omega) f.within).le)
  have w := div_le_div_of_nonneg_right h d.b0.le
  rw [offset,add_div]
  have z := mul_le_mul_of_nonneg_right d.p.band.debit d.e0
  rw [upperDebit,div_mul_eq_mul_div] at z
  have t := d.p.cap
  rw [premium] at t
  linarith only [w,t,z]

theorem expanded :
    energy m r G H ≤ offset n m r (excess r G H)*(1-excess r G H)+avgSlack m r G H+
      lo r (n-r)*higherLoss m r G H+
      xParam m*(1+premium m r)*risk m r G H+
      xParam m*upperDebit m r^3/(2*varianceRoot)*Real.sqrt (spread m r G H)+
      (xParam m^2*higherLoss m r G H+avgSlack m r G H^2)/(4*lowWeight (m+1) r) := by
  have y := d.b0
  have z := root_pos
  apply le_of_mul_le_mul_left _ y
  have q : lowWeight (m+1) r * (xParam m*(1+premium m r)*risk m r G H) =
      lowWeight m r*(xParam m*risk m r G H) := by
    rw [premium]
    field_simp
    ring
  have t : lowWeight (m+1) r *
      (xParam m*upperDebit m r^3/(2*varianceRoot)*Real.sqrt (spread m r G H)) =
      xParam m*upWeight m r*
        ((upWeight m r/lowWeight (m+1) r)^2/(2*varianceRoot) * Real.sqrt (spread m r G H)) := by
    rw [upperDebit]
    field_simp
  have e : ∀ t : ℝ, lowWeight (m+1) r*(t/(4*lowWeight (m+1) r)) = t/4 := by
    intro w
    field_simp
  rw [mul_add,e,mul_add,t,mul_add,q]
  linarith only [d.combined]

theorem mu2 : avgSlack m r G H ^ 2 ≤ xParam m^2*z.Z^2 := by
  rw [reward_eq d.q.f d.q.o,mul_pow,neg_sq,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (zeta_nn d.q.f) d.u0.le)
    ((mul_le_of_le_one_right (zeta_nn d.q.f) d.u1).trans (d.p.drift d.q.f)) 2
theorem mu : avgSlack m r G H ≤ -xParam m*(z.Z₀*(1-b.eh)) := by
  have t := mul_le_mul (d.p.drift_low d.q.f) d.small d.um.le (zeta_nn d.q.f)
  rw [reward_eq d.q.f d.q.o,neg_mul,neg_mul,← mul_assoc]
  exact neg_le_neg t

end Block

end Test

#print axioms Test.Block.denom
#print axioms Test.Block.expanded
#print axioms Test.Block.mu
#print axioms Test.Block.mu2
end Erdos1020.Slice.Traces.Peak
