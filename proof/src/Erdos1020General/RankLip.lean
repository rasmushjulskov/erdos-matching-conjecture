import Erdos1020General.RankCosts

/-! The last covariance error is quadratic before taking the common factor 1/m. -/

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

theorem lip_max (s : Rates z.rt z.s) (c : Charges g b z t) :
    lipCost (xParam m) (inclusion m r) (z.lip (inclusion m r)) (higherLoss m r G H) ≤
      xParam m*t.lip := by
  have p := h.p
  have j := h.grad s c
  have x := p.x
  have v := h.a.dn
  have A := mul_le_mul p.high_l h.a.du v p.U0.le
  have l0 := p.l0
  have u := sub_pos.mpr (incl_lt p.hr m)
  have f := p.s.lp
  have a := mul_le_mul (sub_le_sub_left p.low 1) (add_le_add_left h.a.du 1)
    (add_nonneg v zero_le_one) (u.le.trans (sub_le_sub_left p.low 1))
  have b := mul_nonneg u.le (add_nonneg v zero_le_one)
  have t₁ := fraction a (b.trans a) (mul_pos (by norm_num : (0:ℝ) < 4) f)
    (mul_le_mul_of_nonneg_left p.low (by norm_num))
  have d := add_le_add (div_le_div_of_nonneg_right A (by norm_num : (0:ℝ) ≤ 2)) t₁
  have q := add_nonneg (div_nonneg (mul_nonneg l0.le v) (by norm_num : (0:ℝ) ≤ 2))
    (div_nonneg b (mul_pos (by norm_num : (0:ℝ) < 4) l0).le)
  have y := mul_le_mul p.xmax j.2 j.1 (by norm_num)
  have r := mul_le_mul y d q (mul_nonneg (by norm_num) (j.1.trans j.2))
  have e := mul_le_mul_of_nonneg_left (r.trans c.lip) x.le
  unfold lipCost
  linarith only [e]

end Case

end Test

#print axioms Test.Case.lip_max
end Erdos1020.Slice.Traces.Low
