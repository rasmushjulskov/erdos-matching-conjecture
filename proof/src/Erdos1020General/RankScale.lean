import Erdos1020General.RankFluctuation
import Erdos1020General.SectionFactors

/-! Conversion between the two sample sizes and the normalized parameters. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

abbrev remR := Ordered.Sections.R
abbrev normF := Ordered.Sections.factor

def inclusion (m r : ℕ) := remR r * gap m r
def odds (m r : ℕ) := inclusion m r / (1-inclusion m r)

theorem half_gap (hm : 2 ≤ m) (hr : 3 ≤ r) : 1/2 ≤ gap m r := by
  have p := mul_le_of_le_one_right (x_pos hm).le (show 1/(r:ℝ) ≤ 1 from
    div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ r by omega)) (by positivity))
  change 1/2 ≤ 1-xParam m*(1/(r:ℝ))
  linarith only [p,x_half hm]

theorem gap_positive (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < gap m r :=
  lt_of_lt_of_le (by norm_num) (half_gap hm hr)

theorem failure (hr : 3 ≤ r) (m : ℕ) :
    1-inclusion m r = normF m r / r := by
  unfold inclusion remR gap normF Ordered.Sections.factor
  rw [R_eq hr]
  ring

theorem incl_pos (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < inclusion m r := by
  have z : 0 < remR r := by
    unfold remR Ordered.Sections.R
    exact div_pos (by exact_mod_cast (by omega : 0 < r-1)) (by positivity)
  exact mul_pos z (gap_positive hm hr)

theorem incl_lt (hr : 3 ≤ r) (m : ℕ) : inclusion m r < 1 := by
  apply sub_pos.mp
  rw [failure hr]
  exact div_pos (Ordered.Sections.factor_pos _ _) (by positivity)

theorem odds_pos (hm : 2 ≤ m) (hr : 3 ≤ r) : 0 < odds m r :=
  div_pos (incl_pos hm hr) (sub_pos.mpr (incl_lt hr m))

theorem odds_eq (hr : 3 ≤ r) (m : ℕ) :
    odds m r = ((r:ℝ)-1)*gap m r / normF m r := by
  have z : (r:ℝ) ≠ 0 := by positivity
  rw [odds,failure hr,inclusion,remR,R_eq hr,div_div_eq_mul_div]
  field_simp

theorem odds_id (hr : 3 ≤ r) (m : ℕ) :
    odds m r*(1-inclusion m r) = inclusion m r :=
  div_mul_cancel₀ _ (sub_pos.mpr (incl_lt hr m)).ne'

theorem odds_add (hr : 3 ≤ r) (m : ℕ) :
    odds m r+gap m r/normF m r = (r:ℝ)*gap m r/normF m r := by
  rw [odds_eq hr]
  ring

variable (f : Frame m r M T)
include f

theorem outside {Y : Row n} (hy : Y ∈ space (r-1) (Fin n)) :
    Yᶜ.card = m*r := by
  have g := f.ground
  have hr := f.hr
  rw [Nat.succ_mul] at g
  rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hy).2]
  omega

theorem pop_cast : (n:ℝ) = (m:ℝ)*r*normF m r := by
  have g := f.ground
  have hr := f.hr
  have hm := f.hm
  rw [Nat.succ_mul] at g
  have c : n = m*r+(r-1) := by omega
  rw [c,Nat.cast_add,Nat.cast_mul,normF,Ordered.Sections.factor,Ordered.Sections.R]
  field_simp

theorem cut_scale : (1-inclusion m r)*Outer.cutScale n r = 1 := by
  have hr := f.hr
  have hm := f.hm
  have h := f.ground
  rw [Nat.succ_mul] at h
  have g : n-r+1 = m*r := by
    have := Nat.mul_le_mul_right r hm
    omega
  have e := Ordered.Sections.factor_pos m r
  rw [failure hr,Outer.cutScale,g,Nat.cast_mul,pop_cast f]
  unfold normF
  field_simp

theorem square_increment (hm : 3 ≤ m) (G : Family n) (H : Row n → ℝ) :
    JointAvg r (fun X Y => Outer.increment (tail m r G H) X Y ^ 2) ≤
      2*(1-inclusion m r)*xParam m^2*higherLoss m r G H := by
  have h := mul_le_mul_of_nonneg_left (deletion_cost f hm G H)
    (sub_nonneg.mpr (incl_lt f.hr m).le)
  rw [Outer.cut,← mul_assoc,cut_scale f,one_mul] at h
  exact h.trans_eq (by ring)

#print axioms cut_scale
#print axioms square_increment
end Erdos1020.Slice.Traces.Low
