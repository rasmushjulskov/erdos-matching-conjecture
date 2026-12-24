import Erdos1020General.PeakNoise

/-! The two endpoint tests force an upper bound on the variance whenever a label reaches the shift threshold. -/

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

theorem line :
    (a.m₀+a.m₁*(b.S-shift m r G H w))*a.L ≤
    g.b*(g.R*a.L-shift m r G H w+xParam m*a.k)-
      xParam m*(a.w/(2*(1-b.eh))+g.c^2/(4*(1-b.eh)*g.b*a.w)*(b.S-shift m r G H w)) := by
  have t := mul_le_mul_of_nonneg_left v.u.mx v.d.p.band.x.le
  have k := mul_le_mul_of_nonneg_left v.u.m0 (sub_nonneg.mpr v.d.p.band.xmax)
  have f := mul_le_mul_of_nonneg_right v.u.m1 v.e0
  have g₀ := v.d.p.band.b0
  have h := v.d.um
  have w₀ := v.u.wp
  have u := mul_le_mul_of_nonneg_right v.d.p.band.xmax
    (mul_nonneg (div_nonneg (sq_nonneg g.c)
      (by positivity : 0 ≤ 4*(1-b.eh)*g.b*a.w)) v.e0)
  simp only [div_eq_mul_inv] at t k f u ⊢
  linarith only [t,k,f,u]

theorem low_bound :
    (a.m₀+a.m₁*(b.S-shift m r G H w))*energy m r G H ≤
    offer m r w G H - noise m r w G H := by
  apply le_of_mul_le_mul_left _ v.p.L0
  have h := mul_le_mul_of_nonneg_right v.line v.d.v.le
  rw [sub_mul] at h
  rw [mul_sub a.L,← mul_assoc a.L,mul_comm a.L]
  exact h.trans (sub_le_sub v.offer_low v.noise_bound)

theorem impossible (ends : Ends b a) : False := by
  have up := Ends.between v.p v.u ends v.e0 v.e1
  have t := mul_lt_mul_of_pos_right up v.d.v
  have j := mul_pos (add_pos_of_pos_of_nonneg v.u.mp (mul_nonneg v.u.mq.le v.e0)) v.d.v
  have e := sub_pos.mpr (v.e1.trans_lt v.p.Hp)
  have p := mul_le_mul v.intercept v.low_bound j.le (e.le.trans v.intercept)
  rw [← mul_assoc] at p
  exact (not_lt_of_ge (p.trans v.high_bound)) t

end Trial

end Test

#print axioms Test.Trial.line
#print axioms Test.Trial.low_bound
#print axioms Test.Trial.impossible
end Erdos1020.Slice.Traces.Peak
