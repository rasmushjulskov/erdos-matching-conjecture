import Erdos1020General.PeakCredit

/-! After scaling by the missing mass, a single rational tangent controls the square root for every larger mass. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

private theorem increase {s u P D : ℝ} (p : 0 ≤ P) (d : 0 ≤ D) (pos : 0 ≤ s)
    (h : s ≤ u) : s^2*(P+D*u) ≤ u^2*(P+D*s) := by
  have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos h 2) p
  have k := mul_le_mul_of_nonneg_right h (mul_nonneg (mul_nonneg pos (pos.trans h)) d)
  linarith only [t,k]

private theorem tangent_sqrt {s u P D A w x e : ℝ}
    (p : 0 ≤ P) (d : 0 ≤ D) (pos : 0 ≤ s) (h : s ≤ u) (dx : 0 ≤ x)
    (a : 0 ≤ A) (wp : 0 < w) (t : P+D*s ≤ w^2+A)
    (v : e ≤ x^2*(P+D*u)) :
    s*Real.sqrt e ≤ x*(w+A/(2*w))*u := by
  have up := pos.trans h
  have wa : 0 ≤ w+A/(2*w) := by positivity
  have b : w^2+A ≤ (w+A/(2*w))^2 := by
    have eq : 2*w*(A/(2*w)) = A := by field_simp
    rw [add_sq,eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have f := (increase p d pos h).trans (mul_le_mul_of_nonneg_left (t.trans b) (sq_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt v) pos)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg x)]

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {a : Bid ℝ} {w : Fin n}

namespace Trial
variable (v : Trial i m r g z b a M T G H w)
include v


theorem cap :
    varianceCap m r w G H ≤
    xParam m^2*(g.c^2*((1+(1/96:ℝ)^2-shift m r G H w)/g.b)+z.dc*a.D*(1-excess r G H)) := by
  have h := pow_le_pow_left₀ (lo_nonneg ..) (v.d.p.band.scale v.d.q.f.ground) 2
  have t := (mul_le_mul_of_nonneg_left v.allow (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right h (div_nonneg v.lee v.d.p.band.b0.le))
  rw [varianceCap,mul_add,mul_assoc z.dc a.D]
  rw [mul_pow,mul_assoc] at t
  exact add_le_add t (mul_le_mul_of_nonneg_left v.cost (sq_nonneg _))

theorem tangent :
    (1-b.eh)*Real.sqrt (varianceCap m r w G H) ≤
      xParam m*(a.w+(g.c^2*(b.S-shift m r G H w)/g.b)/(2*a.w))*(1-excess r G H) := by
  have t := div_nonneg (mul_nonneg (sq_nonneg g.c) v.e0) v.d.p.band.b0.le
  apply tangent_sqrt (mul_nonneg (sq_nonneg _) (div_nonneg v.lee v.d.p.band.b0.le))
    (mul_nonneg v.d.p.cut.dp.le v.p.Dp.le) v.d.um.le v.d.small v.d.p.band.x.le t v.u.wp _ v.cap
  simp only [div_eq_mul_inv]
  have z := v.u.wl
  simp only [div_eq_mul_inv] at z
  linarith only [z]

theorem noise_bound :
    a.L*noise m r w G H ≤
    xParam m*(a.w/(2*(1-b.eh))+g.c^2/(4*(1-b.eh)*g.b*a.w)*(b.S-shift m r G H w)) *
      energy m r G H := by
  have b₀ := v.d.p.band.b0
  have u := v.d.um
  have y := v.e0
  have x := v.d.p.band.x
  have p := v.u.wp
  have t := mul_le_mul_of_nonneg_left v.tangent v.p.L0.le
  apply le_trans _ (mul_le_mul_of_nonneg_left v.h (by positivity))
  rw [noise]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1-b.eh) by positivity)
  calc
    _ = a.L*((1-b.eh)*Real.sqrt (varianceCap m r w G H)) := by ring
    _ ≤ _ := t
    _ = _ := by field_simp; ring

end Trial

end Test

#print axioms Test.Trial.tangent
#print axioms Test.Trial.noise_bound
end Erdos1020.Slice.Traces.Peak
