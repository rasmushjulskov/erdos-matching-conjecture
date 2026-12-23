import Erdos1020General.RankLoss

/-! The cost of the Lipschitz error is quadratic in the reciprocal matching size. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def lipCost (x l k D₀ : ℝ) := x^2*k*(l*D₀/2+(1-l)*(D₀+1)/(4*l))

theorem scalar_fee {x l k D₀ : ℝ} (a : 0 < l) (b : l < 1) :
    k/(4*(l/(1-l)))*(x^2+x^2*D₀+(l/(1-l))^2*(2*(1-l)*x^2*D₀)) =
      lipCost x l k D₀ := by
  have t := sub_pos.mpr b
  rw [lipCost]
  field_simp
  <;> ring

theorem fee_bound (q : Scene m r M T G H) {k : ℝ} (hk : 0 ≤ k) :
    fee m r G H k ≤ lipCost (xParam m) (inclusion m r) k (higherLoss m r G H) := by
  have hm := q.hm
  have hr := q.f.hr
  have f := noise_bound q.f (by omega) G H
  have h := div_nonneg hk (mul_pos (by norm_num : (0:ℝ) < 4) (odds_pos q.f.hm hr)).le
  rw [← scalar_fee (incl_pos q.f.hm hr) (incl_lt hr m)]
  exact mul_le_mul_of_nonneg_left (f.trans (add_le_add_left (add_le_add_left (slack_sq q) _) _)) h

#print axioms scalar_fee
#print axioms fee_bound
end Erdos1020.Slice.Traces.Low
