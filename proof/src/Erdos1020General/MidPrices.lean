import Erdos1020General.MidEnergy
import Erdos1020General.Outer48Report

/-! The second price is a maximum. Check both terms and keep the denominator in the correction for a lower singleton. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
variable {κ n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Span
variable {i : ℕ} {d : Rank ℝ} (z : Span κ i m r d)
include z

theorem price1 : firstPrice m r ≤ d.F/(1-d.F) :=
  fraction z.bound z.f.le (sub_pos.mpr z.e.f1) (sub_le_sub_left z.high _)

theorem term1 :
    lowerFail (m+1) r/(1-(1+R r)*lowerFail (m+1) r) ≤ d.J := by
  have a := mul_le_mul (add_le_add (le_refl 1) z.upper) z.high z.elo.le
    (add_nonneg zero_le_one z.ru.le)
  exact (fraction z.high z.f.le z.e.double (sub_le_sub_left a _)).trans z.c.j1

theorem term2 :
    lowerFail m r*(1-1/((r:ℝ)-1))/(1-2*lowerFail (m+1) r) ≤ d.J := by
  have a : 0 ≤ 1-1/((r:ℝ)-1) :=
    sub_nonneg.mpr ((div_le_iff₀ z.rp).mpr (by linarith only [z.r2]))
  have b := mul_le_mul z.bound (sub_le_sub_left z.urat 1) a z.f.le
  exact (fraction b ((mul_nonneg z.flo.le a).trans b) z.e.pair
    (sub_le_sub_left (mul_le_mul_of_nonneg_left z.high (by norm_num)) _)).trans z.c.j2

theorem price2 : secondPrice m r ≤ d.J :=
  max_le z.term1 z.term2

theorem second_nn : 0 ≤ secondPrice m r :=
  le_trans (div_nonneg z.elo.le (guards (by have := z.hm; omega : 15 ≤ m) z.hr).second.le)
    (le_max_left _ _)

theorem fee : firstLow m r ≤ d.K := by
  have h : (3:ℝ) ≤ i := by exact_mod_cast z.hi
  have u : 0 < (i:ℝ)-1-1/(κ:ℝ)*((i:ℝ)-1-1) := by
    linarith only [h,mul_le_mul_of_nonneg_right z.k1 (show 0 ≤ (i:ℝ)-1-1 by linarith only [h])]
  apply le_trans _ z.c.k
  apply fraction z.bound z.f.le u
  nlinarith only [z.it,mul_le_mul_of_nonneg_left z.xmax
    (show 0 ≤ (r:ℝ)-2 by linarith only [z.r2]),
    mul_nonneg (sub_nonneg.mpr z.it) (sub_nonneg.mpr z.k2.le)]

theorem fee_nn : 0 ≤ firstLow m r := by
  apply div_nonneg z.flo.le
  linarith only [z.r2,mul_le_mul_of_nonneg_left (z.xmax.trans z.k1)
    (show 0 ≤ (r:ℝ)-2 by linarith only [z.r2])]

theorem first_nn : 0 ≤ firstPrice m r :=
  div_nonneg z.flo.le (sub_nonneg.mpr z.ehi.le)

theorem charge_nn {v : Report} (h : From48.Budget m r v) : 0 ≤ v.charge m r := by
  have p := h.fees.1.trans h.fees.2.1
  have w : 0 < v.w := lt_trans (by norm_num) h.window
  exact le_min z.first_nn (add_nonneg (mul_nonneg z.second_nn (sub_nonneg.mpr h.fees.2.2.2))
    (mul_nonneg z.fee_nn (div_nonneg p w.le)))

theorem low_fee : lowerFail (m+1) r/d.I ≤ feeLow m r := by
  rw [feeLow,show lowerFail (m+1) r/d.I = 1/d.I*lowerFail (m+1) r by ring]
  exact mul_le_mul_of_nonneg_right z.ret z.elo.le

theorem shift : 13/250*upWeight (m+1) r/(1-lowerFail (m+1) r) ≤
    13/250*(1-d.b)/(1-d.F) := by
  have u := up_pos (show 2 ≤ m+1 by have := z.hm; omega) (by have := z.hr; omega : 2 ≤ r)
  exact fraction (mul_le_mul_of_nonneg_left z.up (by norm_num))
    (mul_nonneg (by norm_num) (u.le.trans z.up)) (sub_pos.mpr z.e.f1) (sub_le_sub_left z.high _)

end Span

#print axioms Span.price2
#print axioms Span.fee
#print axioms Span.charge_nn
#print axioms Span.shift
end Erdos1020.Slice.Traces.Outer.Test.Mid
