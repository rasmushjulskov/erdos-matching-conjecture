import Erdos1020General.RankLink
import Erdos1020General.OuterExtent
import Erdos1020General.WeightSharp

/-! Uniform domain of the secant on every extension of a successful parent. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

theorem compare_low (hm : 2 ≤ m) (hr : 3 ≤ r) :
    0 < eMin (m+1) r ∧ eMin (m+1) r ≤ eMin m r ∧ eMin m r ≤ 1 := by
  have t : lowerFail (m+1) r ≤ lowerFail m r := by
    rw [Outer.Test.swap (by omega) (by omega),Outer.Test.swap hm (by omega)]
    exact lower_mono (by omega) hm (by omega)
  have p := show 0 < 1/(r:ℝ) by positivity
  change 0 < 1/(r:ℝ)*lowerFail (m+1) r ∧ _ ∧ 1/(r:ℝ)*lowerFail m r ≤ 1
  refine ⟨mul_pos p (lower_pos (by omega) (by omega)),mul_le_mul_of_nonneg_left t p.le,?_⟩
  exact (mul_le_of_le_one_right p.le (lower_lt hm (by omega)).le).trans
    (div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ r by omega)) (by positivity))

theorem ratio_le (hm : 4 ≤ m) (hr : 3 ≤ r) :
    gap m r * (lowWeight m r/lowWeight (m+1) r)*(1-eMin m r) ≤
      (1+xParam m^2)*(1-eMin (m+1) r) := by
  have l := compare_low (by omega : 2 ≤ m) hr
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have a := low_pos (by omega : 2 ≤ m) (by omega : 2 ≤ r)
  have g : gap m r ≤ 1 := sub_le_self _ (by positivity)
  have v : lowWeight m r/lowWeight (m+1) r ≤ 1+xParam m^2 := by
    rw [div_le_iff₀ b,xParam]
    linarith only [Weights.delta_cap hm (by omega : 2 ≤ r)]
  exact mul_le_mul ((mul_le_of_le_one_left (div_pos a b).le g).trans v)
    (sub_le_sub_left l.2.1 _) (sub_nonneg.mpr l.2.2) (by positivity)

structure Domain (m r : ℕ) (c h : ℝ) : Prop where
  ceiling : (1+xParam m^2)*(1-eMin (m+1) r) ≤ c*(1-xParam m)
  slope : inclusion m r ≤ h*(1-xParam m)

theorem inside (f : Frame m r M T) (hm : 4 ≤ m) (p : Pair (m+1) r G H) (ls : LSStatement m r)
    {c h : ℝ} (t : Domain m r c h) : Cap m r G H c h := by
  intro Y hy pos
  have z := parent_positive f p ls hy pos
  refine ⟨z,?_⟩
  intro X hx hY
  have hr := f.hr
  obtain ⟨i,out,rfl⟩ := difference_one (by omega) hx hY
  have x0 := sub_pos.mpr (lt_of_le_of_lt (x_half f.hm) (by norm_num : (1:ℝ)/2 < 1))
  apply (mul_le_mul_iff_right₀ x0).mp
  apply (insert_le f p ls hy pos out).trans
  rw [← w_id f.hm f.hr G H Y]
  have e := (ratio_le hm hr).trans t.ceiling
  linarith only [e,mul_le_mul_of_nonneg_right t.slope z]

#print axioms ratio_le
#print axioms inside
end Erdos1020.Slice.Traces.Low
