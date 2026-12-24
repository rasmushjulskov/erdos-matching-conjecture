import Erdos1020General.LinkPriceTariff

/-! A constant variance threshold over the entire remaining interval. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ} {e : ℝ} {f : Factors ℝ}
variable {b : Fees ℝ}
variable {c : LineData ℝ} {P : ℝ}
variable {u : Tariff ℝ}

namespace GoodTariff
variable (t : GoodTariff z b u) (p : Window z f e)
include t p

theorem upper_left (h : e ≤ 27/100) : u.V ≤ (1-e)*z.primary e := by
  apply weighted_min (a := z.primary) _ p.l h _ t.vl t.vr
  · intro l v a
    unfold Axis.primary Axis.q
    ring
  exact sub_le_sub_right (add_le_add_right
    (mul_le_mul_of_nonneg_left p.mid.le (mul_pos p.al0 p.xgap).le) _) _

theorem upper_right (h : e ≤ 27/100) : u.V ≤ (1-e)*z.secondary b e := by
  apply weighted_min (a := z.secondary b) _ p.l h _ t.wl t.wr
  · intro l v a
    unfold Axis.secondary Axis.primary Axis.q Axis.drift
    ring
  have g := mul_le_mul_of_nonneg_right t.mon (sub_nonneg.mpr p.mid.le)
  unfold Axis.secondary Axis.primary Axis.q Axis.drift
  linarith only [g]

theorem threshold (v : CheckedFees z b) (h : e ≤ 27/100) :
    u.V ≤ (credit f e b.G-f.x^2*(ratio f+f.x^4))*(1-e) := by
  have d := p.roof_drift
  have g := div_le_div_of_nonneg_left (mul_nonneg p.g.x0.le v.gamma) p.g.b0 p.bhi
  have w := mul_le_mul p.x2 (add_le_add p.alH p.x4)
    (add_nonneg p.a0R.le (by positivity)) ((sq_nonneg _).trans p.x2)
  have f₁ : z.primary e - f.x*(z.drift e-b.G/z.b) ≤
      credit f e b.G-f.x^2*(ratio f+f.x^4) := by
    unfold Axis.primary credit
    rw [mul_sub f.x,← mul_div_assoc]
    linarith only [p.q,w,g,d]
  apply le_trans _ (mul_le_mul_of_nonneg_right f₁ p.ulo.le)
  rcases le_total (z.drift e-b.G/z.b) 0 with l|l
  · refine (t.upper_left p h).trans ?_
    rw [mul_comm _ (1-e)]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [mul_nonpos_of_nonneg_of_nonpos p.g.x0.le l]) p.ulo.le
  refine (t.upper_right p h).trans ?_
  rw [mul_comm _ (1-e)]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right p.x l) _) p.ulo.le

end GoodTariff

#print axioms GoodTariff.upper_left
#print axioms GoodTariff.upper_right
#print axioms GoodTariff.threshold
end Erdos1020.Slice.LinkPrice
