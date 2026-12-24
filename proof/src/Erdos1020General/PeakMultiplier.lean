import Erdos1020General.PeakModes
import Erdos1020General.SectionFactors

/-! Exact squared multiplier for the disjoint residual and the normalization by the global disjoint ratio. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

def gap3 (m r : ℕ) := 1-3*xParam m*(1/(r:ℝ))
def weight (m r : ℕ) := Ordered.Sections.R r ^ 2 * (1-2*(1/(r:ℝ))) * gap m r / (gap2 m r ^ 2 * gap3 m r)

theorem gap_as (j : ℕ) (hm : 2 ≤ m) (hr : 3 ≤ r) :
    1-(j:ℝ)*xParam m*(1/(r:ℝ)) = ((m:ℝ)*r-j)/(m*r:ℝ) := by
  have pm : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have pr : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [xParam]
  field_simp

theorem gaps (hm : 2 ≤ m) (hr : 3 ≤ r) :
    gap m r = ((m:ℝ)*r-1)/(m*r:ℝ) ∧ gap2 m r = ((m:ℝ)*r-2)/(m*r:ℝ) ∧
    gap3 m r = ((m:ℝ)*r-3)/(m*r:ℝ) := by
  refine ⟨?_,?_,?_⟩
  · simpa [gap,xParam] using gap_as 1 hm hr
  · simpa [gap2,xParam] using gap_as 2 hm hr
  · simpa [gap3] using gap_as 3 hm hr

theorem weight_factor (a : Fin n) (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    Slice.factor (ground a).card r (r-1) 2 =
      (rate n r)^2 * (xParam m)^2 * weight m r := by
  have p := sizes a hm hr pop
  have z := Nat.mul_le_mul_right r hm
  have q : (3:ℝ) < (m:ℝ)*r := by exact_mod_cast (by omega : 3 < m*r)
  have q1 : (0:ℝ) < (m:ℝ)*r-1 := by linarith
  have q2 : (0:ℝ) < (m:ℝ)*r-2 := by linarith
  have q3 : (0:ℝ) < (m:ℝ)*r-3 := by linarith
  have pm : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have pr : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have e := gaps hm hr
  have l : 1-2*(1/(r:ℝ)) = ((r:ℝ)-2)/r := by field_simp
  rw [Slice.factor,p.2.2,p.2.1,ratio_step _ _ 1,ratio_step _ _ 1,ratio_one,ratio_one,rate_eq hm hr pop,
    weight,e.1,e.2.1,e.2.2,xParam,Ordered.Sections.R,l]
  simp only [Nat.sub_sub,show 1+1=2 from rfl,show 2+1=3 from rfl]
  rw [Nat.cast_sub (by omega : 3 ≤ m*r),Nat.cast_sub (by omega : 2 ≤ m*r),
    Nat.cast_sub (by omega : 1 ≤ m*r),Nat.cast_sub (by omega : 2 ≤ r),
    Nat.cast_sub (by omega : 1 ≤ r)]
  push_cast
  field_simp

theorem weight_nn (a : Fin n) (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    0 ≤ weight m r := by
  have d := factor_nn (ground a).card r (r-1) 2
  rw [weight_factor a hm hr pop] at d
  have hp := rate_pos (by omega) (off_size hm (by omega) pop).2.1
  have hm' := x_pos hm
  exact nonneg_of_mul_nonneg_right d (by positivity)

#print axioms weight_factor
#print axioms weight_nn
end Erdos1020.Slice.Traces.Peak
