import Erdos1020General.OuterExtent

/-! A single formula bounds both avoidance probabilities on a complete interval of ranks, including an infinite last interval. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.From48
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
variable {i j : ℕ}

def finite (i : ℕ) :=
  exact ((48*i-1-47).descFactorial (i-1)) ((48*i-1).descFactorial (i-1))

theorem finite_value (hi : 3 ≤ i) : (finite i).value = lowerFail 48 i := by
  rw [← finiteF_eq (by decide) (by omega)]
  change (_:ℝ) / _ = _
  rw [finiteF]
  push_cast
  rfl

theorem low_finite (hm : 48 ≤ m) (hr : 3 ≤ r) (hj : r ≤ j) :
    (atRank j).value ≤ lowerFail (m+1) r := by
  rw [rank_value (by omega),swap (by omega) (by omega)]
  have f := lower_limit (by omega : 1 ≤ j-1) (by omega : 2 ≤ m+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at f
  refine f.trans ?_
  rw [swap (by omega) (by omega),swap (show 2 ≤ r by omega) (by omega)]
  exact lower_mono (by omega) (by omega) hj

theorem low_infty (hm : 48 ≤ m) (hr : 3 ≤ r) :
    (32:ℝ)/87 ≤ lowerFail (m+1) r := by
  apply le_trans _ (lower_limit (by omega : 1 ≤ m) (by omega))
  refine le_trans ?_ (one_div_le_one_div_of_le (Weights.power_pos m) (Weights.power_upper (by omega)))
  norm_num

theorem high_any (hm : 48 ≤ m) (hi : 3 ≤ i) (hl : i ≤ r) :
    lowerFail m r ≤ (finite i).value := by
  rw [finite_value hi,swap (by omega) (by omega),swap (show 2 ≤ 48 by decide) (by omega)]
  apply le_trans (lower_mono (by omega) (by decide : 2 ≤ 48) hm)
  rw [swap (by omega) (by decide),swap (show 2 ≤ i by omega) (by decide)]
  exact lower_mono (by decide) (by omega) hl

#print axioms low_finite
#print axioms low_infty
#print axioms high_any
end Erdos1020.Slice.Traces.Outer.Test.From48
