import Erdos1020General.OuterGroup

/-! Aggregate the cost of randomizing the deleted mark on both layers.
A common centre is used before subtracting the squared overall mean. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {a : ℕ → ℝ}

def tariff (m r : ℕ) (T : Row n) (a : ℕ → ℝ) :=
  price m r*points r m (T.card-r+1) a + points (r-1) m (T.card-r+1) a

def levy (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (a : ℕ → ℝ) (X : Row n) :=
  price m r*budget r (T.card-r+1) M (ind G) X a + budget (r-1) (T.card-r+1) M H X a

def balanceCost (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  penaltyAt M (fun i => atMark m r M T G H i X-price m r) (markMean m r M T G H X-price m r)

def energy (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) :=
  (avg (layer r T) (balanceCost m r M T G H))-(markMean m r M T G H T-price m r)^2

theorem tariff_nn (p : Frame m r M T) (ha : ∀ j, 0 < a j) : 0 ≤ tariff m r T a := by
  have hr := p.hr
  exact add_nonneg (mul_nonneg (price_pos p.hm (by omega)).le (points_nn ha _ _ _)) (points_nn ha _ _ _)

theorem weighted_cost (p : Frame m r M T) (o : Pair (m+1) r G H) (ha : ∀ j, 0 < a j) (X : Row n) :
    penaltyAt M (fun i => debt m r M T G H i X) (barDebt m r M T G H X) ≤
      tariff m r T a*levy m r M T G H a X := by
  have hr := p.hr
  have hm : 2 ≤ M.card := by rw [p.size]; exact p.hm
  have u := (price_pos p.hm (by omega : 2 ≤ r)).le
  have h := penalty_add
    (penalty_scale (class_cost hm (ind_range G) ha r (T.card-r+1) X) (price m r))
    (class_cost hm o.range ha (r-1) (T.card-r+1) X)
    (mul_nonneg u (points_nn ha _ _ _)) (points_nn ha _ _ _)
    (mul_nonneg u (budget_nn ha (ind_range G) _ _ _ _)) (budget_nn ha o.range _ _ _ _)
  rw [p.size] at h
  rw [bar_debt p,tariff,levy]
  have e : (fun i => debt m r M T G H i X) = fun i =>
      price m r * loss r (T.card-r+1) (M.erase i) (ind G) X+
        loss (r-1) (T.card-r+1) (M.erase i) H X := by
    funext i
    exact normalized p.hm (by omega)
  rw [e]
  exact h

theorem levy_mean (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (a : ℕ → ℝ) :
    avg (layer r T) (levy m r M T G H a) = levy m r M T G H a T := by
  have h := p.room
  have u : r ≤ T.card := by omega
  unfold levy budget
  rw [avg_add,avg_mul_left,paid_marginal le_rfl u,paid_marginal (Nat.sub_le _ _) u]

theorem bar_nonneg (p : Frame m r M T) (o : Pair (m+1) r G H) (X : Row n) :
    0 ≤ barDebt m r M T G H X := by
  have hr := p.hr
  rw [bar_debt p]
  exact add_nonneg (mul_nonneg (price_pos p.hm (by omega)).le
    (Draw.nonneg_average M fun _ _ => loss_nn (ind_range G) _ _ _ _))
    (Draw.nonneg_average M fun _ _ => loss_nn o.range _ _ _ _)

theorem balance_cap (p : Frame m r M T) (o : Pair (m+1) r G H) (ha : ∀ j, 0 < a j)
    (hx : X ∈ layer r T) :
    balanceCost m r M T G H X ≤ W m r G H X + tariff m r T a*levy m r M T G H a X := by
  have t := W_range p o hx
  have l := t.2.trans (ind_range G X).2
  have e (i) (hi : i ∈ M) :
      (atMark m r M T G H i X-price m r-(markMean m r M T G H X-price m r))^2 =
      (debt m r M T G H i X-barDebt m r M T G H X)^2 := by
    rw [decompose p hi,bar_eq p]
    ring
  apply le_trans _ (add_le_add le_rfl (weighted_cost p o ha X))
  rw [balanceCost,penaltyAt,avg_congr e,bar_eq p,penaltyAt]
  linarith only [sq_le t.1 l,mul_nonneg t.1 (bar_nonneg p o X)]

theorem aggregate (p : Frame m r M T) (o : Pair (m+1) r G H) (ha : ∀ j, 0 < a j) :
    energy m r M T G H ≤ mass m r G H T+tariff m r T a*levy m r M T G H a T := by
  have t := p.room
  have h := avg_mono fun X hx => balance_cap p o ha (X := X) hx
  rw [avg_add,W_mean (by omega),avg_mul_left,levy_mean p] at h
  exact le_trans (sub_le_self _ (sq_nonneg _)) (h.trans (add_le_add (W_cap p o) le_rfl))

#print axioms tariff_nn
#print axioms weighted_cost
#print axioms levy_mean
#print axioms bar_nonneg
#print axioms balance_cap
#print axioms aggregate
end Erdos1020.Slice.Traces.Outer
