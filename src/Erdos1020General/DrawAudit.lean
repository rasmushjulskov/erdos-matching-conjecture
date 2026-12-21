import Erdos1020General.DrawValues

/-! Exact tests of the two rounding rules and of the singleton block
in the second recurrence. -/

namespace Erdos1020.Slice.Traces.Draw
open Erdos1020.Domains

def omittedPair : Data := { profile 0 with a := (profile 0).a.set 2 0 }
def omittedSingleton : Data := { profile 0 with b := (profile 0).b.set 1 0 }
def roundedEven : Data := { profile 0 with m := (profile 0).m.set 8 112158 }
def roundedOdd : Data := { profile 0 with m := (profile 0).m.set 7 13726 }

set_option maxHeartbeats 1500000 in
theorem rounded_tests :
    ¬ omittedPair.check ∧ ¬ omittedSingleton.check ∧ ¬ roundedEven.check ∧ ¬ roundedOdd.check := by
  decide +kernel

theorem data_range (k r : ℕ) (z : Region) :
    0 ≤ (values k r z).cap ∧ 0 ≤ (values k r z).variance ∧
    (k ≤ 4 → (values k r z).cap = 5/2 ∧ (values k r z).variance = 9/4) := by
  unfold values
  have t := numberFor_le k r z
  have h (i : ℕ) (hi : i ≤ 8) :
      0 ≤ (profile i).cap ∧ 0 ≤ (profile i).variance := by
    interval_cases i <;> decide +kernel
  refine ⟨(h _ t).1,(h _ t).2,fun e => ?_⟩
  rw [numberFor,ite_eq_left e]
  decide +kernel

#print axioms rounded_tests
#print axioms data_range
end Erdos1020.Slice.Traces.Draw
