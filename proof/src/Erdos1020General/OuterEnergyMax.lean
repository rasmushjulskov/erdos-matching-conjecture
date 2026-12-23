import Erdos1020General.OuterConstants

/-! Compare both energy prices monotonically, retaining the improvement on singletons. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

namespace Span
variable {i : ℕ} {d : Rank ℝ} (z : Span i m r d)
include z

theorem sy : 0 < 1-1/96*d.U :=
  sub_pos.mpr (by linarith only [z.e.up])

theorem sx : 0 < 1-xParam m := sub_pos.mpr (z.xmax.trans_lt (by norm_num))

theorem beta {k : ℕ} (hk : 2 ≤ k) (p : d.E ≤ lowerFail k r) : d.b ≤ lowWeight k r := by
  have hr : 2 ≤ r := by have := z.hr; omega
  have ur : d.R ≤ 1 := z.e.ur.trans z.e.up
  have et : d.E < 1 := z.e.ef.trans_lt z.e.f1
  have a : 0 < 1-(1-d.R)*d.E := sub_pos.mpr
    (lt_of_le_of_lt (mul_le_of_le_one_left z.e.ep.le (sub_le_self _ z.e.rp.le)) et)
  have f := lower_lt hk hr
  have c := lower_pos hk hr
  have t : 0 < 1-1/(r:ℝ)*lowerFail k r := sub_pos.mpr
    (lt_of_le_of_lt (mul_le_of_le_one_left c.le
      (by have := z.R0; unfold R at this; linarith only [this])) f)
  apply z.c.bet.trans
  rw [beta_eq hk hr,div_le_div_iff₀ a t]
  have u := mul_nonneg (sub_nonneg.mpr z.lower)
    (mul_nonneg z.e.ep.le (sub_nonneg.mpr f.le))
  have v := mul_nonneg z.R0.le (sub_nonneg.mpr p)
  unfold R at u v
  linarith only [u,v]

theorem up : upWeight (m+1) r ≤ 1-d.b :=
  sub_le_sub_left (z.beta (by have := z.hm; omega) z.lt) _

theorem cost : price m r ≤ 1/d.b-1 := by
  have t := z.beta z.hm' z.low
  have p := z.c.bp.trans_le t
  rw [price,upWeight,sub_div,div_self p.ne']
  exact sub_le_sub (one_div_le_one_div_of_le z.c.bp t) le_rfl

theorem total : totalCap m r ≤ d.C := by
  have p := (price_pos z.hm' (by have := z.hr; omega)).le.trans z.cost
  have a := fraction z.cost p (by norm_num : (0:ℝ) < 1-1/96) (sub_le_sub_left z.xmax 1)
  have b := fraction z.upper z.ru.le z.sy
    (sub_le_sub_left (mul_le_mul z.xmax z.upper z.R0.le (by norm_num)) 1)
  rw [totalCap,div_mul_eq_mul_div,one_mul]
  exact le_trans (fraction (add_le_add a b)
    (add_nonneg (div_nonneg p (by norm_num)) (div_nonneg z.ru.le z.sy.le))
    (by norm_num) (sub_le_sub_left z.xmax _)) z.c.C

theorem one : oneCap m r ≤ d.C₁ := by
  have h := z.sx
  have x := z.x
  have s := z.rp
  have a := div_le_self z.flo.le (show 1 ≤ 1+(xParam m/(1-xParam m))/((r:ℝ)-1) by
    exact le_add_of_nonneg_right (by positivity))
  have b : (1-lowerFail m r)/R r+lowerFail m r = xi m r := by
    rw [xi,add_mul,one_mul]
    congr 1
    rw [div_eq_iff z.R0.ne']
    have hr : 2 ≤ r := by have := z.hr; omega
    have e := price_eq z.hm' hr
    rw [fail_eq z.hm' hr] at e
    unfold R
    rw [← e]
    ring
  have t := (add_le_add (le_refl ((1-lowerFail m r)/R r)) a).trans (b.le.trans z.xi_bounds.2)
  exact le_trans (fraction t z.p.xi.le (by norm_num)
    (pow_le_pow_left₀ (by norm_num) (sub_le_sub_left z.xmax 1) 2)) z.c.C1

end Span

end Test

#print axioms Test.Span.beta
#print axioms Test.Span.up
#print axioms Test.Span.total
#print axioms Test.Span.one
end Erdos1020.Slice.Traces.Outer
