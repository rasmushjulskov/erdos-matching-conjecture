import Erdos1020General.OuterRates

/-! Two simultaneous bounds for the mean marked loss. The second keeps
the entire lower singleton term and the zero upper singleton term. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

def firstPrice (m r : ℕ) := lowerFail m r/(1-lowerFail (m+1) r)

def secondPrice (m r : ℕ) :=
  max (lowerFail (m+1) r/(1-(1+(1-1/(r:ℝ)))*lowerFail (m+1) r))
      (lowerFail m r*(1-1/((r:ℝ)-1))/(1-2*lowerFail (m+1) r))

theorem first_estimate (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    markedLoss m r M T G H T ≤ firstPrice m r*mass m r G H T := by
  have hm := p.hm
  have hr := p.hr
  have a : 2 ≤ m+1 := by omega
  have b : 2 ≤ r := by omega
  have e := lower_pos a b
  have f := lower_lt a b
  have t : 0 < 1-failure (m+1) r := by
    rw [fail_eq a b]
    exact sub_pos.mpr ((mul_le_of_le_one_left e.le (sub_le_self _ (by positivity))).trans_lt f)
  rw [markedLoss,← p.spent,(p.pay o).1,(p.pay o).2,mul_add]
  have z := charge_order (a := 1) (u := firstPrice m r) (d := price (m+1) r)
    p le_rfl (decreasing_ind o.shifted) (ind_range G) (price_pos hm b).le
    (by rw [top_old p];exact t) (by rw [rate_top p,top_old p];exact rate_top_all hm hr)
  have w := charge_order (a := 1) (u := firstPrice m r) (c := 1) (d := 1)
    p (Nat.sub_le r 1) o.dec o.range zero_le_one
    (by rw [low_old p];exact sub_pos.mpr f) (by
      rw [rate_low p,low_old p,one_mul,mul_one,firstPrice,div_mul_cancel₀ _ (sub_pos.mpr f).ne'])
  rw [one_mul,one_mul] at w
  rw [← p.size] at z w
  rw [← p.size]
  exact add_le_add z w

theorem double_price_top (hm : 2 ≤ m) (hr : 3 ≤ r) (g : Guards m r) :
    price m r*lowerFail m r ≤ secondPrice m r*price (m+1) r*
      (1-(1+(1-1/(r:ℝ)))*lowerFail (m+1) r) := by
  have h : lowerFail (m+1) r/(1-(1+(1-1/(r:ℝ)))*lowerFail (m+1) r) ≤ secondPrice m r :=
    le_max_left _ _
  rw [div_le_iff₀ g.second] at h
  apply (scaled_top hm hr).trans
  linarith only [mul_le_mul_of_nonneg_left h (price_pos (by omega : 2 ≤ m+1)
    (by omega : 2 ≤ r)).le]

theorem double_price_low (p : Frame m r M T) (g : Guards m r) :
    weight 2 (r-1) m (shift m r (r-1) T) ≤
      secondPrice m r*weight 2 (r-1) m (chance (r-1) m T.card) := by
  have hm := p.hm
  have hr := p.hr
  have h : lowerFail m r*(1-1/((r:ℝ)-1))/(1-2*lowerFail (m+1) r) ≤ secondPrice m r :=
    le_max_right _ _
  rw [div_le_iff₀ g.first] at h
  exact ((rate_low_double p).trans h).trans (mul_le_mul_of_nonneg_left (low_double p)
    ((div_pos (lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)) g.second).le.trans
      (le_max_left _ _)))

theorem second_estimate (p : Frame m r M T) (o : OnLine (m+1) r G H) (g : Guards m r)
    (pos : 0 < mass m r G H T) :
    markedLoss m r M T G H T ≤ secondPrice m r*((1-shareOne m r M T G H)*mass m r G H T)+
      firstLow m r*single (r-1) M H T := by
  have hm := p.hm
  have hr := p.hr
  have t : 1 ≤ M.card := by rw [p.size]; omega
  have b : 2 ≤ r := by omega
  have z := charge_order (a := 2) (u := secondPrice m r) (d := price (m+1) r)
    p le_rfl (decreasing_ind o.shifted) (ind_range G) (price_pos hm b).le
    (by rw [top_double p];exact g.second) (by
      have h := rate_top p
      rw [split_weight (by omega) (by omega),upper_zero p,zero_add] at h
      rw [top_double p,h]
      exact double_price_top hm hr g)
  have w := charge_order (a := 2) (u := secondPrice m r) (c := 1) (d := 1)
    p (Nat.sub_le r 1) o.dec o.range zero_le_one (g.first.trans_le (low_double p))
    (by rw [one_mul,mul_one];exact double_price_low p g)
  have e := p.spent G H
  rw [(p.pay o).1,(p.pay o).2] at e
  change price (m+1) r*paid 1 r M (ind G) T (chance r M.card T.card)+
    paid 1 (r-1) M H T (chance (r-1) M.card T.card) = _ at e
  rw [split_paid (by omega) t,split_paid (by omega) t,p.singles.1,p.singles.2,p.size] at e
  have cost := (single_budget p o pos).2.2.2.2
  rw [feeTop,feeLow] at cost
  have a : (1-shareOne m r M T G H)*mass m r G H T =
      price (m+1) r*paid 2 r M (ind G) T (chance r m T.card)+
      paid 2 (r-1) M H T (chance (r-1) m T.card) := by linarith only [e,cost]
  rw [markedLoss,split_paid (by omega) t,split_paid (by omega) t,upper_zero p,lower_one p,a]
  rw [one_mul,one_mul] at w
  linarith only [z,w]

#print axioms first_estimate
#print axioms double_price_top
#print axioms double_price_low
#print axioms second_estimate
end Erdos1020.Slice.Traces.Outer
