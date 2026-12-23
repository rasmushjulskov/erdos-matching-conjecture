import Erdos1020General.RankBudget

/-! A common point ceiling, with the deletion term retained, and its marked improvement. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

def singleCap (m r : ℕ) (h : ℝ) :=
  (1+xParam m)*(1+xParam m^2-1/(r:ℝ)*(1-h))

theorem point_scalar {y x A B b e h F N : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (b0 : 0 < b) (bb : b ≤ B) (u : A = 1-B) (n : 1 ≤ N)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (e1 : e ≤ 1) (f : 0 ≤ F) (cap : F ≤ 1+x)
    (d : B-b ≤ b*x^2) :
    F*(1-(A+(B-b)*(1-e)))/b-F*B*y*(1-h)*N/b ≤ (1+x)*(1+x^2-y*(1-h)) := by
  have t := sub_nonneg.mpr h1
  have v := sub_nonneg.mpr bb
  have w : 0 ≤ 1+x^2-y*(1-h) :=
    sub_nonneg.mpr ((mul_le_of_le_one_left t y1).trans
      ((sub_le_self _ h0).trans (le_add_of_nonneg_right (sq_nonneg _))))
  apply le_trans _ (mul_le_mul_of_nonneg_right cap w)
  rw [← sub_div,div_le_iff₀ b0]
  have z : 1-(A+(B-b)*(1-e))-B*y*(1-h)*N ≤ (1+x^2-y*(1-h))*b := by
    have q := mul_le_mul_of_nonneg_right bb (mul_nonneg y0 t)
    have g := le_mul_of_one_le_right (mul_nonneg (mul_nonneg (b0.le.trans bb) y0) t) n
    rw [u]
    linarith only [q,g,d,mul_le_of_le_one_right v e1]
  linarith only [mul_le_mul_of_nonneg_left z f]

theorem point (f : Frame m r M T) (hm : 4 ≤ m) (o : OnLine (m+1) r G H) :
    pointCap m r G H ≤ singleCap m r (mean (r-1) H) := by
  have hr := f.hr
  have hn := f.within
  have e : siteScale n r = normF m r := by
    rw [siteScale,f.ext_eq,pop_cast f]
    field_simp
  have p := avg_range (S := space (r-1) (Fin n)) fun i _ => o.range i
  have t : excess r G H ≤ 1 := by
    rw [← gap_mean hn.le]
    exact (o.gap_prob (by omega)).mean_range.2
  have u : 0 ≤ inflation n r := by
    have a : (r:ℝ) ≤ n := by exact_mod_cast hn.le
    have b : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact div_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)
  rw [pointCap,e,o.test_average hn.le,singleCap]
  exact point_scalar (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ r by omega)) (by positivity))
    (low_pos (by omega) (by omega)) (ordered_weight f.hm hr) rfl
    (factor_one _ _) p.1 p.2 t u f.inflated (Weights.delta_cap hm (by omega))

theorem label_cap (f : Frame m r M T) (o : OnLine (m+1) r G H) (i : Fin n) :
    label m r G H i ≤ pointCap m r G H :=
  (f.region_caps o le_rfl le_rfl i).2.1

#print axioms point
#print axioms label_cap
end Erdos1020.Slice.Traces.Low
