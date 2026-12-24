import Erdos1020General.PeakScale

/-! The a priori variance bound holds before any split by the maximum label. -/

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


theorem ordered :
    xParam m*upperDebit m r^3/(2*varianceRoot)*Real.sqrt (spread m r G H) ≤
    xParam m*(g.a*g.a^2/(2*(1479/1250))*t.W) := by
  have h := pow_le_pow_left₀ v.d.price_pos.le v.d.p.band.debit 3
  have p := mul_pos (by norm_num : (0:ℝ) < 2) root_pos
  have z := mul_le_mul (div_le_div_of_nonneg_right h p.le) v.spreadRoot
    (Real.sqrt_nonneg _) (div_nonneg (pow_nonneg v.d.alpha_pos.le 3) p.le)
  rw [mul_div_assoc, mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left z v.d.p.band.x.le)
  rw [varianceRoot,show g.a^3 = g.a*g.a^2 by ring]

theorem total : energy m r G H ≤ t.M := by
  have a := mul_le_mul (v.d.p.band.scale v.d.q.f.ground) v.lower v.d.D
    (mul_nonneg v.d.p.band.x.le v.d.c0)
  have nn : 0 ≤ risk m r G H := Real.sqrt_nonneg _
  have f := mul_le_mul (mul_le_mul_of_nonneg_left
    (add_le_add_right v.d.p.cap 1) v.d.p.band.x.le)
    v.riskMax nn (mul_nonneg v.d.p.band.x.le (by positivity))
  have p := (mul_le_mul_of_nonneg_left v.c.K v.d.p.band.x.le).trans
    (mul_le_mul_of_nonneg_right v.d.p.band.xmax v.c.kp)
  apply le_trans _ v.c.M
  linarith only [v.d.expanded,v.main,v.d.mu,a,f,v.ordered,v.square_bill,p]

end UpperCase

theorem Block.early (d : Block i m r g z b M T G H) (h : Limits g z b t) :
    energy m r G H ≤ t.M := by
  rcases le_total 1 (energy m r G H) with w|w
  · exact UpperCase.total ⟨d,h,w⟩
  · exact w.trans h.one

open scoped Arithmetic in
def checkTop (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (t : Top Wire) :=
  (checkFits g z b &&ₒ checkLimits g z b t).code

open scoped Arithmetic in
theorem top_ok {g : Gauge Wire} {z : Shelf Wire} {b : View Wire} {t : Top Wire}
    (h : checkTop g z b t = true) : Fits g.read z.read b.read ∧ Limits g.read z.read b.read t.read := by
  let s := checkFits g z b &&ₒ checkLimits g z b t
  have w := s.sound h
  exact ⟨Fits.sound _ _ _ w.1,Limits.sound _ _ _ _ w.2⟩

end Test

#print axioms Test.Block.early
#print axioms Test.top_ok
end Erdos1020.Slice.Traces.Peak
