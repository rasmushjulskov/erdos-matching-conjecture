import Erdos1020General.LinkPriceInfinity
import Erdos1020General.OuterExtent

/-! Exact finite and infinite end tests. A zero upper rank means an
unbounded interval. All numeric comparisons use the existing rational wire. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}

def finiteAt (m r : ℕ) :=
  Outer.Test.exact ((m*r-1-(m-1)).descFactorial (r-1)) ((m*r-1).descFactorial (r-1))

def level (j : ℕ) := if j = 0 then Outer.Test.exact 3678794 10000000 else atRank j

open scoped Arithmetic in
def edge (a : Wire) (j : ℕ) : Wire :=
  if j = 0 then a / (Outer.Test.exact 3678795 10000000)
  else a / (atRank j * (1-1/Outer.Test.number j)) - 1/(Outer.Test.number j-1)

theorem finite_at (hm : 2 ≤ m) (hr : 3 ≤ r) :
    (finiteAt m r).value = lowerFail m r := by
  rw [← finiteF_eq hm (by omega)]
  change (_:ℝ) / _ = _
  rw [finiteF]
  push_cast
  rfl

theorem finite_lower (hm : 2 ≤ m) (hr : 3 ≤ r) (hj : r ≤ j) :
    (atRank j).value ≤ lowerFail (m+1) r := by
  rw [rank_value (by omega),swap (by omega) (by omega)]
  have f := lower_limit (by omega : 1 ≤ j-1) (by omega : 2 ≤ m+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at f
  refine f.trans ?_
  rw [swap (by omega) (by omega),swap (show 2 ≤ r by omega) (by omega)]
  exact lower_mono (by omega) (by omega) hj

theorem level_le (hm : 2 ≤ m) (hr : 3 ≤ r) (hj : j = 0 ∨ r ≤ j) :
    (level j).value ≤ lowerFail (m+1) r := by
  rw [level]
  split_ifs with h
  · exact exp_nine.1.trans ((one_div_le_one_div_of_le (Weights.power_pos _)
      (power_exp (by omega : 1 ≤ m))).trans (lower_limit (by omega) (by omega)))
  exact finite_lower hm hr (hj.resolve_left h)

theorem le_finite (hk : 2 ≤ k) (hm : k ≤ m) (hi : 3 ≤ i) (hl : i ≤ r) :
    lowerFail m r ≤ (finiteAt k i).value := by
  rw [finite_at hk hi,swap (by omega) (by omega),swap hk (by omega)]
  apply le_trans (lower_mono (by omega) hk hm)
  rw [swap (by omega) hk,swap (show 2 ≤ i by omega) hk]
  exact lower_mono hk (by omega) hl

theorem edge_value (a : Wire) (hr : 3 ≤ r) : (edge a r).value = reciprocal a.value r := by
  have p : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have g : 0 < Weights.power (r-1) := Weights.power_pos _
  rw [edge,ite_eq_right (by omega : r ≠ 0)]
  change a.value / ((atRank r).value*(1-1/(r:ℝ))) - 1/((r:ℝ)-1) = _
  rw [rank_value hr,reciprocal,lead_eq hr]
  congr 1
  rw [show 1-1/(r:ℝ) = ((r:ℝ)-1)/r by field_simp]
  field_simp

theorem edge_le {v : Wire} (hr : 3 ≤ r) (hj : j = 0 ∨ r ≤ j) (ha : 8/9 ≤ v.value) :
    (edge v j).value ≤ reciprocal v.value r := by
  rcases hj with rfl|h
  · change v.value/(3678795/10000000) ≤ _
    have w : 0 < v.value := by linarith
    apply le_trans _ (reciprocal_exp hr ha)
    have z := (div_le_div_of_nonneg_left w.le (one_div_pos.mpr (Real.exp_pos 1)) exp_nine.2)
    rwa [div_div_eq_mul_div _ 1,div_one] at z
  rw [edge_value _ (hr.trans h)]
  exact reciprocal_anti hr h ha

#print axioms finite_at
#print axioms level_le
#print axioms le_finite
#print axioms edge_value
#print axioms edge_le
end Erdos1020.Slice.LinkPrice
