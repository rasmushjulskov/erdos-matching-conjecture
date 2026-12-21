import Erdos1020General.DyadLogs

/-! The four rational tail allowances at the actual fixed-point precision. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Finset Slice Slice.Parameters

namespace Make

variable {g : Grid} {t : Site g} {a b c D E : Ball} {z : ℝ} {m r : ℕ}

theorem log_cost : (unit:ℝ) * tailL 36 ≤ ((2^32:ℕ):ℝ) := by
  norm_num [unit,precision,tailL,q]

theorem quotient_cost : (unit:ℝ) * tailH 36 ≤ ((2^38:ℕ):ℝ) := by
  norm_num [unit,precision,tailH,q]

theorem relative_cost : (unit:ℝ) * tailG 24 ≤ ((2^12:ℕ):ℝ) := by
  norm_num [unit,precision,tailG]

theorem exp_cost : (unit:ℝ) * expError ≤ 1 := by
  norm_num [unit,precision,expError,Nat.factorial]

theorem extend (h : Contains t a x) {f : ℝ} (u : |y| ≤ f)
    (cost : (unit:ℝ)*f ≤ n) : Contains t (a.widen n) (x+y) := by
  apply h.widen
  rw [add_sub_cancel_left,abs_mul,abs_of_pos unit_pos]
  exact (mul_le_mul_of_nonneg_left u unit_pos.le).trans cost

theorem ok_exp (h : Contains t a x) : Contains t (exp g a) (Real.exp x) := by
  unfold exp
  split
  · rename_i e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    have low := h.norm e.1.1 e.1.2
    have hx : |x| ≤ 2 := by
      apply le_of_mul_le_mul_left _ unit_pos
      rw [mul_comm (unit:ℝ) 2]
      exact low.trans (by exact_mod_cast e.2)
    have w := ok_nest h 0 60
    rw [nest_exp] at w
    apply w.widen
    rw [abs_mul,abs_of_pos unit_pos,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_left (exp_60 hx) unit_pos.le).trans exp_cost
  exact Contains.reject _ _

theorem ok_relative (h : Contains t a x) (q : |y| ≤ tailG 24) :
    Contains t ((nest g a 1 23).widen (2^12)) (relSeries 24 x+y) := by
  have v := ok_nest h 1 23
  rw [nest_rel] at v
  exact extend v q relative_cost

end Make

#print axioms Make.log_cost
#print axioms Make.quotient_cost
#print axioms Make.relative_cost
#print axioms Make.exp_cost
#print axioms Make.ok_exp
#print axioms Make.ok_relative
end Erdos1020.Dyad
