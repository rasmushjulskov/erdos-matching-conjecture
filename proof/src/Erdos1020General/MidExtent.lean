import Erdos1020General.Outer48Extent

/-! The upper bound for the avoidance probability at a variable cutoff. The lower bounds do not depend on it. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
variable {κ n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
variable {i j : ℕ}

def finite (κ i : ℕ) :=
  exact ((κ*i-1-(κ-1)).descFactorial (i-1)) ((κ*i-1).descFactorial (i-1))

theorem finite_value (hk : 2 ≤ κ) (hi : 3 ≤ i) : (finite κ i).value = lowerFail κ i := by
  rw [← finiteF_eq hk (by omega)]
  change (_:ℝ) / _ = _
  rw [finiteF]
  push_cast
  rfl

theorem high_any (hk : 2 ≤ κ) (hm : κ ≤ m) (hi : 3 ≤ i) (hl : i ≤ r) :
    lowerFail m r ≤ (finite κ i).value := by
  rw [finite_value hk hi,swap (by omega) (by omega),swap hk (by omega)]
  apply le_trans (lower_mono (by omega) hk hm)
  rw [swap (by omega) hk,swap (show 2 ≤ i by omega) hk]
  exact lower_mono hk (by omega) hl

#print axioms high_any
end Erdos1020.Slice.Traces.Outer.Test.Mid
