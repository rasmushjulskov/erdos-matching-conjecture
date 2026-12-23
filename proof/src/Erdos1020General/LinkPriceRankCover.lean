import Erdos1020General.LinkPriceAxis
import Erdos1020General.LinkPriceRankLoss
import Erdos1020General.WeightSharp
import Erdos1020General.SectionFactors

/-! Covering all matching sizes above a given cutoff. Single ranks
use the exact weight at the cutoff. Wider bands pay for the finite
population with half the reciprocal matching size. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m k r i j : ℕ} {a : ℝ}
open Ordered.Sections
variable {z : Axis ℝ}

open scoped Arithmetic in
def weightAt (k i : ℕ) : Wire :=
  let y := 1/Outer.Test.number i
  let t := finiteAt k i
  (1-y)*t/(1-y*t)

theorem weight_at (hk : 2 ≤ k) (hi : 3 ≤ i) :
    (weightAt k i).value = lowWeight k i := by
  change (1-1/(i:ℝ))*(finiteAt k i).value/(1-1/(i:ℝ)*(finiteAt k i).value) = _
  rw [finite_at hk hi,beta_eq hk (by omega)]

theorem weight_decreasing (hk : 2 ≤ k) (hr : 3 ≤ r) (le : k ≤ m) :
    lowWeight m r ≤ lowWeight k r := by
  induction m,le using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih =>
    have u := Weights.delta (hk.trans h) (by omega : 2 ≤ r)
    exact (sub_nonneg.mp (le_trans (by positivity) u)).trans ih

open scoped Arithmetic in
def discount (u : Axis Wire) : Wire := 1-u.X/2

open scoped Arithmetic in
def checkWeights (k i j : ℕ) (u : Axis Wire) : Check :=
  if i = j then weightAt (k+1) i ≤ₒ u.b &&ₒ weightAt k i ≤ₒ u.B
  else 1/u.b ≤ₒ edge (1-u.X/2) j &&ₒ u.b*(1+u.x2) ≤ₒ u.B

theorem upper_weights {u : Axis Wire} (hk : 49 ≤ k) (hm : k ≤ m) (hi : 3 ≤ i)
    (b : Cuts i j r) (p : Edges u.read) (x : xParam m ≤ u.read.X)
    (h : (checkWeights k i j u).claim) :
    lowWeight (m+1) r ≤ u.read.b ∧ lowWeight m r ≤ u.read.B := by
  obtain ⟨hl,hu⟩ := b
  have hr := hi.trans hl
  unfold checkWeights at h
  split_ifs at h with e
  · have eq : r = i := by omega
    subst r
    obtain ⟨l,v⟩ := h
    exact ⟨(weight_decreasing (by omega) hi (Nat.succ_le_succ hm)).trans
        ((weight_at (by omega) hi).symm.le.trans l),
      (weight_decreasing (by omega) hi hm).trans ((weight_at (by omega) hi).symm.le.trans v)⟩
  obtain ⟨l,v⟩ := h
  have a : 8/9 ≤ 1-u.read.X/2 := by linarith only [p.X1]
  have low : 1/u.read.b ≤ reciprocal (1-u.read.X/2) r :=
    le_trans l (edge_le (v := discount u) hr hu a)
  have w : reciprocal (1-u.read.X/2) r ≤ reciprocal (1-xParam m/2) r :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith only [x]) (lead_pos hr).le) _
  have g : lowWeight (m+1) r ≤ u.read.b :=
    (one_div_le_one_div (p.bp.trans_le p.bl) (low_pos (by omega) (by omega))).mp
      (low.trans (w.trans (shrink_bounds (by omega : 1 ≤ m) hr).1))
  have s := Weights.delta_cap (by omega : 4 ≤ m) (by omega : 2 ≤ r)
  have add : lowWeight m r ≤ lowWeight (m+1) r*(1+xParam m^2) := by
    unfold xParam
    linarith only [s]
  refine ⟨g,add.trans (le_trans ?_ v)⟩
  change lowWeight (m+1) r*(1+xParam m^2) ≤ u.read.b*(1+u.read.X*u.read.X)
  rw [← sq]
  exact mul_le_mul g (add_le_add_right (pow_le_pow_left₀ (x_pos (by omega)).le x 2) _)
    (by positivity) (p.bp.trans_le p.bl).le

theorem lead_bounded (hi : 3 ≤ i) (hl : i ≤ r)
    (y : z.y = 1/(i:ℝ)) (h : reciprocal 1 i ≤ 1/z.b₀) :
    lead r ≤ 2*z.slope := by
  have ip : 0 < (i:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < i by omega))
  have f : z.y/z.R = 1/((i:ℝ)-1) := by
    change z.y/(1-z.y) = _
    rw [y,show 1-1/(i:ℝ) = ((i:ℝ)-1)/i by field_simp]
    field_simp
  have u := (reciprocal_anti hi hl (by norm_num : (8:ℝ)/9 ≤ 1)).trans h
  have l := one_div_le_one_div_of_le ip (sub_le_sub_right (by exact_mod_cast hl : (i:ℝ) ≤ r) 1)
  change lead r ≤ 2*((1/z.b₀+z.y/z.R)/2)
  rw [f]
  unfold reciprocal at u
  linarith only [l,u]

#print axioms weight_at
#print axioms weight_decreasing
#print axioms upper_weights
#print axioms lead_bounded
end Erdos1020.Slice.LinkPrice
