import Erdos1020General.PeakTop

/-! Use the vertex or the upper endpoint of the quadratic, then discard the nonnegative part of the mean-square loss. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {t : Top ℝ}

namespace UpperCase
variable (v : UpperCase i m r g z b t M T G H)
include v

theorem lower : higherLoss m r G H ≤ t.D := by
  let f := g.a+(1/96:ℝ)^4-b.π
  have k : 0 ≤ f := by simpa only [show (1/96:ℝ)^2*(1/96:ℝ)^2 = (1/96:ℝ)^4 by ring] using v.c.co
  have h := v.c.D
  rw [show (1/96:ℝ)^2*(1/96:ℝ)^2 = (1/96:ℝ)^4 by ring] at h
  have z := mul_le_mul_of_nonneg_left v.d.large k
  unfold f at z
  linarith only [v.h,v.d.loss,z,h]

theorem spread_max : spread m r G H ≤ (1-b.el)*(b.eh-b.π) :=
  mul_le_mul v.d.large (sub_le_sub v.d.h v.d.saved_low) (sub_nonneg.mpr v.d.saved_high)
    (v.d.u0.le.trans v.d.large)

theorem riskMax : risk m r G H ≤ t.T :=
  Real.sqrt_le_iff.mpr ⟨v.c.tp,(mul_le_mul v.spread_max v.lower v.d.D
    ((spread_pos v.d.q.f v.d.q.o).trans v.spread_max)).trans v.c.T⟩
theorem spreadRoot : Real.sqrt (spread m r G H) ≤ t.W :=
  Real.sqrt_le_iff.mpr ⟨v.c.wp,v.spread_max.trans v.c.W⟩

theorem quadratic :
    (1+g.a*excess r G H)*(1-excess r G H) ≤ (1+g.a*t.e)*(1-t.e) := by
  have y := mul_nonneg v.d.alpha_pos.le (sq_nonneg (excess r G H-t.e))
  rcases v.c.pick with k|k
  · have h := sub_nonneg.mpr (v.d.h.trans_eq k.symm)
    linarith only [y,mul_nonneg v.c.e h]
  · linarith only [y,congrArg (· * (excess r G H-t.e)) k]

theorem main : offset n m r (excess r G H)*(1-excess r G H) ≤
    (1+g.a*t.e)*(1-t.e)+(1/96:ℝ)^2 := by
  have z := mul_le_mul_of_nonneg_right v.d.denom v.d.u0.le
  rw [add_mul] at z
  exact z.trans (add_le_add v.quadratic (mul_le_of_le_one_right (sq_nonneg _) v.d.u1))

theorem square_bill :
    (xParam m^2*higherLoss m r G H+avgSlack m r G H^2)/(4*lowWeight (m+1) r) ≤
      xParam m*(1/96*(t.D+z.Z^2)/(4*g.b)) := by
  have q := (add_le_add (mul_le_mul_of_nonneg_left v.lower (sq_nonneg (xParam m))) v.d.mu2)
  rw [← mul_add,pow_two] at q
  have prod := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left v.d.p.band.xmax v.d.p.band.x.le) (add_nonneg v.c.D0 (sq_nonneg z.Z))
  have w := mul_nonneg (mul_nonneg v.d.p.band.x.le (by norm_num : (0:ℝ) ≤ 1/96))
    (add_nonneg v.c.D0 (sq_nonneg z.Z))
  rw [← mul_div_assoc,← mul_assoc,pow_two (xParam m)]
  exact fraction (q.trans prod) w (mul_pos (by norm_num) v.d.p.band.b0)
    (mul_le_mul_of_nonneg_left v.d.p.band.b (by norm_num))

end UpperCase

end Test

#print axioms Test.UpperCase.lower
#print axioms Test.UpperCase.riskMax
#print axioms Test.UpperCase.main
#print axioms Test.UpperCase.square_bill
end Erdos1020.Slice.Traces.Peak
