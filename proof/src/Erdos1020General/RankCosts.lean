import Erdos1020General.RankValues

/-! Bound the missing-parent and the square terms before applying the origin price. -/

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

theorem miss_max (w : Nonnegative z) (u : Budget g b z) (c : Charges g b z t) :
    missCost z.d m r (mean (r-1) H) (energy m r G H) z.w.u z.w.j ≤
      t.err+z.w.j+t.through := by
  have p := h.p
  have j := w.valid.nu0
  have e := mul_le_mul_of_nonneg_left h.a.hu j
  have v := mul_nonneg j h.hu0
  have f := mul_le_mul e p.debit h.debit0 v
  have l := (mul_le_mul_of_nonneg_right f (h.res u).pos).trans c.err
  have k := mul_le_mul p.upper h.a.hu h.h0 p.U0.le
  have y := mul_le_mul k (h.cut_max w) (h.cut_nonneg w) (mul_nonneg p.U0.le h.hu0)
  exact add_le_add (add_le_add_left l _) (y.trans c.through)

theorem sq_max (c : Charges g b z t) :
    squarePrice (xParam m) (lo r (n-r)) (lowWeight (m+1) r) (higherLoss m r G H) ≤
      xParam m*t.sq := by
  have p := h.p
  have x := p.x
  have b0 := p.b0.trans_le p.b
  have y := p.b0.trans_le p.e.be
  have l := fraction p.xmax (by norm_num) (by norm_num : (0:ℝ) < 1-1/96)
    (sub_le_sub_left p.xmax 1)
  have f := mul_le_mul l p.both b0.le (by norm_num)
  have j := mul_le_mul f h.a.du h.a.dn (by positivity)
  have v := one_div_le_one_div_of_le (mul_pos (by norm_num : (0:ℝ) < 16) p.b0)
    (mul_le_mul_of_nonneg_left p.b (by norm_num))
  have a := add_nonneg (show 0 ≤ 1/(16*lowWeight (m+1) r) by positivity)
    (mul_nonneg (mul_nonneg (div_nonneg x.le p.sx.le) b0.le) h.a.dn)
  have d := mul_le_mul (p.scale h.q.f.ground) (add_le_add v j) a (mul_nonneg x.le p.s.cp.le)
  rw [mul_assoc (xParam m) g.c] at d
  exact d.trans (mul_le_mul_of_nonneg_left c.sq x.le)

theorem cov_max (s : Rates z.rt z.s) (u : Budget g b z) (c : Charges g b z t) :
    diffCost m r n (z.lip (inclusion m r)) z.w.a z.w.b ≤ xParam m*t.cov := by
  have p := h.p
  obtain ⟨P,Q,k⟩ := s.has
  have l0 := p.l0
  rw [diffCost,Design.lip,mul_div_cancel₀ _ l0.ne',mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p.x.le
  refine le_trans ?_ c.cov
  have a := add_le_add_right (mul_le_mul_of_nonneg_right (p.rate_bound h.q.f.ground) u.b0) (z.w.a/2)
  have d : 0 ≤ rate n r := by
    rw [rate_eq p.hm' p.hr h.q.f.ground]
    exact div_nonneg p.x.le p.d0.le
  have f := add_nonneg (div_nonneg u.a (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg d u.b0)
  have l := mul_le_mul_of_nonneg_left p.residual k.qn
  rw [← mul_div_assoc,mul_one] at l
  rw [← mul_assoc]
  exact mul_le_mul l a f (div_nonneg k.qn (by norm_num))

end Case

end Test

#print axioms Test.Case.miss_max
#print axioms Test.Case.sq_max
#print axioms Test.Case.cov_max
end Erdos1020.Slice.Traces.Low
