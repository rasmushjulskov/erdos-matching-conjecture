import Erdos1020General.OuterEntry

/-! A single formula bounds both avoidance probabilities on a complete interval of ranks, including an infinite last interval. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

variable {i j : ℕ}

def Cuts (i j r : ℕ) := i ≤ r ∧ (j = 0 ∨ r ≤ j)

def finite (i : ℕ) :=
  exact ((96*i-1-95).descFactorial (i-1)) ((96*i-1).descFactorial (i-1))

def atRank (j : ℕ) := exact ((j-1)^(j-1)) (j^(j-1))

theorem swap (hm : 2 ≤ m) (hr : 2 ≤ r) : lowerFail m r = lowerFail r m := by
  have room : (m-1)+(r-1) ≤ m*r-1 := by
    have := Nat.mul_le_mul_right r hm
    have := Nat.mul_le_mul_left m hr
    omega
  apply inv_injective
  rw [← one_div,← one_div (lowerFail r m),lower_eq hm hr,lower_eq hr hm,Nat.mul_comm r m,div_div_eq_mul_div,one_mul,
    div_div_eq_mul_div,one_mul,Weights.exchange room]

theorem finite_value (hi : 3 ≤ i) : (finite i).value = lowerFail 96 i := by
  rw [← finiteF_eq (by decide) (by omega)]
  change (_:ℝ) / _ = _
  rw [finiteF]
  push_cast
  rfl

theorem rank_value (hj : 3 ≤ j) :
    (atRank j).value = 1/Weights.power (j-1) := by
  have u : 0 < (j:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < j by omega))
  change (((j-1)^(j-1):ℕ):ℝ) / ((j^(j-1):ℕ):ℝ) = _
  rw [Weights.power, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one,
    ← div_pow, one_div, ← inv_pow]
  congr 1
  field_simp
  ring

theorem low_finite (hm : 96 ≤ m) (hr : 3 ≤ r) (hj : r ≤ j) :
    (atRank j).value ≤ lowerFail (m+1) r := by
  rw [rank_value (by omega),swap (by omega) (by omega)]
  have f := lower_limit (by omega : 1 ≤ j-1) (by omega : 2 ≤ m+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at f
  refine f.trans ?_
  rw [swap (by omega) (by omega),swap (show 2 ≤ r by omega) (by omega)]
  exact lower_mono (by omega) (by omega) hj

theorem low_infty (hm : 96 ≤ m) (hr : 3 ≤ r) :
    (32:ℝ)/87 ≤ lowerFail (m+1) r := by
  apply le_trans _ (lower_limit (by omega : 1 ≤ m) (by omega))
  refine le_trans ?_ (one_div_le_one_div_of_le (Weights.power_pos m) (Weights.power_upper (by omega)))
  norm_num

theorem high_any (hm : 96 ≤ m) (hi : 3 ≤ i) (hl : i ≤ r) :
    lowerFail m r ≤ (finite i).value := by
  rw [finite_value hi,swap (by omega) (by omega),swap (show 2 ≤ 96 by decide) (by omega)]
  apply le_trans (lower_mono (by omega) (by decide : 2 ≤ 96) hm)
  rw [swap (by omega) (by decide),swap (show 2 ≤ i by omega) (by decide)]
  exact lower_mono (by decide) (by omega) hl

end Test

#print axioms Test.swap
#print axioms Test.low_finite
#print axioms Test.low_infty
#print axioms Test.high_any
end Erdos1020.Slice.Traces.Outer
