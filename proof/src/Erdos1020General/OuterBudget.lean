import Erdos1020General.OuterEnergy

/-! The original costs control every nonnegative tariff. A split price
uses precisely the fraction already spent on one marked label. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {a : ℕ → ℝ} {s : ℕ} {u v : ℝ} {f : Row n → ℝ}

def spend (s : ℕ) (M T : Row n) (f : Row n → ℝ) (a : ℕ → ℝ) :=
  paid 1 s M f T (fun j => chance s M.card T.card j*a j)

theorem spend_nn (b : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (ha : ∀ j, 0 < a j) (s : ℕ) (M T : Row n) :
    0 ≤ spend s M T f a :=
  paid_nn b (fun j _ => mul_nonneg (chance_nn _ _ _ _) (ha j).le) T

theorem budget_order (p : Frame m r M T) (hs : s ≤ r)
    (b : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (ha : ∀ j, 0 < a j) :
    budget s (T.card-r+1) M f T a*avoid s m T.card ≤
      spend s M T f a*avoid s (m-1) (T.card-r+1) := by
  rw [budget,spend,paid,paid,p.size,sum_mul,sum_mul]
  refine sum_le_sum fun j hj => ?_
  have h := zero_rate p hs (mem_Icc.mp hj).2
  unfold massLaw
  linarith only [mul_le_mul_of_nonneg_right h
    (mul_nonneg (ha j).le (block_range b M T s j).1)]

theorem cost_upper (p : Frame m r M T) (G : Family n) (ha : ∀ j, 0 < a j) :
    price m r*budget r (T.card-r+1) M (ind G) T a ≤
    price (m+1) r*spend r M T (ind G) a := by
  have hm := p.hm
  have hr := p.hr
  have h := budget_order p le_rfl (ind_range G) ha
  have t := p.old.1
  rw [p.size] at t
  rw [t,(avoids p).1] at h
  have b : 2 ≤ r := by omega
  have c : 2 ≤ m+1 := by omega
  apply le_of_mul_le_mul_right _ (failure_pos c b)
  have e : price m r*failure m r ≤ price (m+1) r*failure (m+1) r := by
    rw [price_eq hm b,price_eq c b]
    exact sub_le_sub_left (lower_drop hm b) 1
  linarith only [mul_le_mul_of_nonneg_left h (price_pos hm b).le,
    mul_le_mul_of_nonneg_right e (spend_nn (ind_range G) ha r M T)]

theorem cost_lower (p : Frame m r M T) (hm : 96 ≤ m)
    (b : ∀ X, 0 ≤ H X ∧ H X ≤ 1) (ha : ∀ j, 0 < a j) :
    budget (r-1) (T.card-r+1) M H T a ≤
    (1+(xParam m)^2)*spend (r-1) M T H a := by
  have hr := p.hr
  have h := budget_order p (Nat.sub_le r 1) b ha
  have t := p.old.2
  rw [p.size] at t
  rw [t,(avoids p).2] at h
  have pos := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have y : lowerFail m r/lowerFail (m+1) r ≤ 1+(xParam m)^2 := by
    linarith only [second_order hm hr,sq_nonneg (xParam m)]
  rw [div_le_iff₀ pos] at y
  apply le_of_mul_le_mul_right _ pos
  linarith only [h,mul_le_mul_of_nonneg_right y (spend_nn b ha (r-1) M T)]

def splitRate (u v : ℝ) (j : ℕ) := if j = 1 then u else v

theorem positive_rate (hu : 0 < u) (hv : 0 < v) (j : ℕ) : 0 < splitRate u v j := by
  rw [splitRate]
  split <;> assumption

theorem split_spend (hs : 1 ≤ s) (hm : 1 ≤ M.card) (T : Row n) (f : Row n → ℝ) (u v : ℝ) :
    spend s M T f (splitRate u v) =
      v*loss s T.card M f T+(u-v)*(chance s M.card T.card 1*single s M f T) := by
  rw [spend,split_paid hs hm]
  change _ = v*paid 1 s M f T (chance s M.card T.card)+_
  rw [split_paid hs hm]
  have z : paid 2 s M f T (fun j => chance s M.card T.card j*splitRate u v j) =
      v*paid 2 s M f T (chance s M.card T.card) := by
    rw [paid,paid,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have h := (mem_Icc.mp hj).1
    rw [splitRate,ite_eq_right (by omega : j ≠ 1)]
    ring
  rw [z,splitRate,ite_eq_left rfl]
  ring

theorem levy_limit (p : Frame m r M T) (o : OnLine (m+1) r G H) (hm : 96 ≤ m)
    (pos : 0 < mass m r G H T) (hu : 0 < u) (hv : 0 < v) :
    levy m r M T G H (splitRate u v) T ≤
      (1+(xParam m)^2)*(v+(u-v)*shareOne m r M T G H)*mass m r G H T := by
  have hr := p.hr
  have mt : 1 ≤ M.card := by rw [p.size]; omega
  have a := positive_rate hu hv
  have e := cost_upper p G a
  have d := cost_lower p hm o.range a
  have c := mul_nonneg (price_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)).le
    (spend_nn (ind_range G) a r M T)
  have t := le_mul_of_one_le_left c (show 1 ≤ 1+xParam m^2 by linarith only [sq_nonneg (xParam m)])
  apply (add_le_add (e.trans t) d).trans
  rw [← mul_add,split_spend (by omega) mt,split_spend (by omega) mt,p.singles.1,p.singles.2]
  have h := (single_budget p o pos).2.2.2.2
  rw [feeTop,feeLow] at h
  have g := p.spent G H
  rw [(p.pay o).1,(p.pay o).2] at g
  apply le_of_eq
  linear_combination (1+xParam m^2)*(v*g+(u-v)*h)

#print axioms budget_order
#print axioms cost_upper
#print axioms cost_lower
#print axioms positive_rate
#print axioms split_spend
#print axioms levy_limit
end Erdos1020.Slice.Traces.Outer
