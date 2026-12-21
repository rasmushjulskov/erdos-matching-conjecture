import Erdos1020General.CapsRun

/-! All 420 points, 41 strips and the simultaneous corner for the cap tests. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc.Caps
open Parameters Erdos1020.Domains Moments

variable {m r : ℕ}

def across (m : ℕ) := (List.range' 3 21).all (grid m)

set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

theorem finite (m : ℕ) (hm : 4 ≤ m) (tm : m ≤ 23) : across m = true := by
  interval_cases m <;> decide +kernel

theorem grid_checked (hm : 4 ≤ m) (hr : 3 ≤ r) (tm : m < 24) (tr : r < 24) :
    Valid (exactInputs m r) false := by
  have t := finite m hm (by omega)
  rw [across,List.all_eq_true] at t
  exact grid_valid hm hr (t r (by simp only [List.mem_range'_1]; omega))

theorem x_checked (r : ℕ) (hr : 3 ≤ r) (tr : r < 24) : stripX r = true := by
  interval_cases r <;> decide +kernel

theorem y_checked (m : ℕ) (hm : 4 ≤ m) (tm : m < 24) : stripY m = true := by
  interval_cases m <;> decide +kernel

theorem both : box = true := by decide +kernel

theorem wrong_table : check Frac.pos true (Frac.grid 4 23) = false := by decide +kernel

theorem verified (hm : 4 ≤ m) (hr : 3 ≤ r) :
    Valid (exactInputs m r) (decide (25 ≤ m+1 ∧ 24 ≤ r)) := by
  rcases Nat.lt_or_ge m 24 with h|h
  · rw [decide_eq_false (by omega : ¬ (25 ≤ m+1 ∧ 24 ≤ r))]
    rcases Nat.lt_or_ge r 24 with t|t
    · exact grid_checked hm hr h t
    exact y_valid hm t (y_checked m hm h)
  rcases Nat.lt_or_ge r 24 with t|t
  · rw [decide_eq_false (by omega : ¬ (25 ≤ m+1 ∧ 24 ≤ r))]
    exact x_valid h hr (x_checked r hr t)
  rw [decide_eq_true (by omega : 25 ≤ m+1 ∧ 24 ≤ r)]
  exact box_valid h t both

#print axioms finite
#print axioms grid_checked
#print axioms x_checked
#print axioms y_checked
#print axioms both
#print axioms wrong_table
#print axioms verified
end Erdos1020.Slice.Traces.Pencil.Calc.Caps
