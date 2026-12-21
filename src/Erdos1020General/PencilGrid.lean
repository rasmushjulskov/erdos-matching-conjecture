import Erdos1020General.PencilFixed

/-! All 462 fixed points of the small variance certificate, with no numerical input. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

namespace Frac

def across (m : ℕ) := (List.range' 3 21).all (accepted m)

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 8192 in
theorem checked (m : ℕ) (hm : 2 ≤ m) (tm : m ≤ 23) : across m = true := by
  interval_cases m <;> decide +kernel

theorem finite {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r) (tm : m < 24) (tr : r < 24) :
    Signs (exactInputs m r) := by
  have t := checked m hm (by omega)
  rw [across,List.all_eq_true] at t
  exact accepted_signs hm hr (t r (by simp only [List.mem_range'_1]; omega))

set_option maxHeartbeats 500000 in
theorem badScale :
    check pos { grid 2 3 with x := invNat 1 } = false := by decide +kernel

theorem badDenominator :
    check pos { grid 2 3 with change := ⟨7,0,0⟩ } = false := by decide +kernel

end Frac

#print axioms Frac.checked
#print axioms Frac.finite
#print axioms Frac.badScale
#print axioms Frac.badDenominator
end Erdos1020.Slice.Traces.Pencil.Calc
