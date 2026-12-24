import Erdos1020General.RankBand

/-! Evaluate the rate, the deletion coefficient and the signal variance on the common rank band. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test
namespace Test

open Ordered.Sections
variable {i j : ℕ} {g : Gauge ℝ}

namespace InBand
variable (p : InBand i m r g)
include p

theorem left : (1-g.U)*g.E ≤ eMin (m+1) r :=
  mul_le_mul p.ys p.lt p.e.ep.le (by positivity)
theorem right : eMin (m+1) r ≤ (1-g.R)*g.F :=
  mul_le_mul p.yt p.high (p.e.ep.trans_le p.lt).le (sub_nonneg.mpr (p.lower.trans p.R1))
theorem d : g.d ≤ gap m r :=
  p.s.dl.trans (sub_le_sub_left (mul_le_mul p.xmax p.yt (by positivity) (by norm_num)) _)
theorem d0 : 0 < gap m r := p.s.dp.trans_le p.d
theorem d1 : gap m r ≤ 1 := sub_le_self _ (mul_nonneg p.x.le (by positivity))
theorem t : g.t ≤ gap2 m r :=
  p.s.tl.trans (sub_le_sub_left (mul_le_mul (mul_le_mul_of_nonneg_left p.xmax (by norm_num))
    p.yt (by positivity) (by norm_num)) _)
theorem t0 : 0 < gap2 m r := p.s.tp.trans_le p.t
theorem low : g.l ≤ inclusion m r :=
  p.s.ll.trans (mul_le_mul p.lower p.d p.s.dp.le p.R0.le)
theorem l0 : 0 < inclusion m r := p.s.lp.trans_le p.low
theorem high_l : inclusion m r ≤ g.U :=
  (mul_le_of_le_one_right p.R0.le p.d1).trans p.upper
theorem price : upWeight (m+1) r / lowWeight (m+1) r ≤ g.a := by
  have b := p.b0.trans_le p.b
  rw [upWeight,sub_div,div_self b.ne']
  exact (sub_le_sub (one_div_le_one_div_of_le p.b0 p.b) le_rfl).trans p.s.al
theorem debit : upperDebit m r ≤ g.a := by
  have u : upWeight m r ≤ upWeight (m+1) r := sub_le_sub_left (ordered_weight p.hm' p.hr) _
  exact (div_le_div_of_nonneg_right u (p.b0.trans_le p.b).le).trans p.price
theorem rate_bound (pop : n = (m+1)*r-1) : rate n r ≤ 1/96/g.d := by
  rw [rate_eq p.hm' p.hr pop]
  exact fraction p.xmax (by norm_num) p.s.dp p.d
theorem signal (pop : n = (m+1)*r-1) : signalCap n m r ≤ g.cap := by
  have l := p.s.dp
  exact (fraction (add_le_add_right (p.rate_bound pop) 1) (by positivity)
    p.b0 p.b).trans p.s.kt
theorem scale (pop : n = (m+1)*r-1) : lo r (n-r) ≤ xParam m*g.c := by
  rw [lo_eq p.hm' p.hr pop,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((fraction p.upper p.U0.le p.s.tp p.t).trans p.s.ct) p.x.le
theorem var_upper : sigma2 m r ≤ xParam m^2*g.sig^2 := by
  rw [sigma2,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (fraction p.upper p.U0.le (mul_pos p.s.dp p.s.tp)
    (mul_le_mul p.d p.t p.s.tp.le p.d0.le)).trans p.s.st
theorem signal_upper (pop : n = (m+1)*r-1) :
    scatter n m r ≤ xParam m^2*(g.sig^2*g.cap) := by
  rw [← mul_assoc]
  have z : 0 ≤ signalCap n m r := by
    rw [signalCap,rate_eq p.hm' p.hr pop]
    exact div_nonneg (add_nonneg zero_le_one (div_nonneg p.x.le p.d0.le)) (p.b0.trans_le p.b).le
  exact mul_le_mul p.var_upper (p.signal pop) z (by positivity)
theorem sx : 0 < 1-xParam m := sub_pos.mpr (p.xmax.trans_lt (by norm_num))
theorem residual : diffScale m r ≤ 1/(1-1/96) := by
  have u : 1-1/96 ≤ 1-xParam m := sub_le_sub_left p.xmax _
  exact fraction p.d1 zero_le_one (by norm_num)
    (u.trans (le_mul_of_one_le_left p.sx.le (factor_one _ _)))

end InBand

end Test

#print axioms Test.InBand.debit
#print axioms Test.InBand.scale
#print axioms Test.InBand.signal_upper
#print axioms Test.InBand.residual
end Erdos1020.Slice.Traces.Low
