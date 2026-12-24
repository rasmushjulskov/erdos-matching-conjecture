import Erdos1020General.RankLip

/-! Sum the costs with the actual sign of each credit, and only then use the upper bound on the reciprocal matching size. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test
namespace Test

open Ordered.Sections
variable {i j : ℕ} {g : Gauge ℝ}

variable {b : Panel ℝ} {z : Design ℝ}

namespace Case
variable (h : Case i m r g b M T G H)
include h

variable {t : Ledger ℝ}

set_option maxHeartbeats 1000000 in
theorem debt_max (s : Rates z.rt z.s) (w : Nonnegative z) (u : Budget g b z)
    (c : Charges g b z t) (f : Bill g b z t) :
    debt z n m r (excess r G H) (mean (r-1) H) (energy m r G H) (higherLoss m r G H) ≤
      t.price*(g.B*energy m r G H+1/96*t.charge)+1/96*t.extra := by
  have p := h.p
  have j := h.phi s c
  have x := p.x
  have d := mul_le_mul_of_nonneg_right p.both h.v0
  have q := mul_le_mul_of_nonneg_left (h.miss_max w u c) x.le
  have a := mul_le_mul_of_nonneg_left f.charge x.le
  have b₁ := mul_le_mul_of_nonneg_left f.extra x.le
  have e := mul_le_mul_of_nonneg_left (add_le_add (add_le_add d (h.sq_max c)) q) j.1
  have k := mul_le_mul_of_nonneg_left a j.1
  have y := mul_nonneg (p.b0.trans_le p.e.be).le h.v0
  have r := add_le_add (mul_le_mul j.2.1
    (add_le_add_right (mul_le_mul_of_nonneg_right p.xmax f.cn) (g.B*energy m r G H))
    (add_nonneg y (mul_nonneg x.le f.cn)) (j.1.trans j.2.1))
    (mul_le_mul_of_nonneg_right p.xmax f.en)
  have l := h.reward_min s c
  dsimp only [debt] at l ⊢
  apply le_trans _ r
  linarith only [e,k,b₁,l,h.lip_max s c,h.cov_max s u c]

end Case

end Test

#print axioms Test.Case.debt_max
end Erdos1020.Slice.Traces.Low
