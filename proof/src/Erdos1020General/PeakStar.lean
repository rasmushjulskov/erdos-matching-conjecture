import Erdos1020General.PeakPressure
import Erdos1020General.RankStar

/-! A uniform variance floor for the large region. The loss of six thousandths covers all finite-population factors. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

theorem star_floor {x y b B : ℝ} (hx : 0 < x) (h : x ≤ 1/96) (hy : 0 < y)
    (k : y ≤ 1/3) (hb : 0 < b) (hB : 0 < B) (h1 : B ≤ 1/2) :
    211/250*((1-b*y/(1-y+b*y))^2/(1-y)) ≤
      17/20*((1+x-2*x*y)*(1-y)*(1-B*x*y)^2 / ((1+x)*(1-x*y)*(1-y+b*y)^2)) := by
  have a : 0 < 1-y := by linarith
  have c := mul_le_mul h k hy.le (by norm_num)
  have d : 0 < 1-x*y := by linarith
  have f : (1+x)*(1-x*y)^2 ≤ 1+x-2*x*y := by
    have e : 0 ≤ 2-(1+x)*y := by
      linarith only [mul_le_mul (add_le_add le_rfl h) k hy.le (by norm_num : 0 ≤ 1+(1/96:ℝ))]
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg x) hy.le) e]
  have z : 1-b*y/(1-y+b*y) = (1-y)/(1-y+b*y) := by field_simp; ring
  have p : 0 ≤ B*x*y := by positivity
  have t : 1-1/576 ≤ 1-B*x*y := by
    linarith only [mul_le_mul h1 c (by positivity) (by norm_num)]
  have l := mul_le_mul (by linarith only [c] : 1-1/288 ≤ 1-x*y)
    (pow_le_pow_left₀ (by norm_num) t 2) (by norm_num) d.le
  have q : 211/250 ≤ 17/20*((1-x*y)*(1-B*x*y)^2) := by linarith only [l]
  rw [z]
  calc
    _ ≤ 17/20*((1-x*y)*(1-B*x*y)^2)*(((1-y)/(1-y+b*y))^2/(1-y)) :=
      mul_le_mul_of_nonneg_right q (by positivity)
    _ = 17/20*((1+x)*(1-x*y)^2*(1-y)*(1-B*x*y)^2 /
        ((1+x)*(1-x*y)*(1-y+b*y)^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f a.le)
        (sq_nonneg _)) (by positivity)) (by norm_num)

theorem Scene.variance_floor (q : Scene m r M T G H) :
    211/250 * ((1-eMin (m+1) r)^2/Ordered.Sections.R r) ≤ energy m r G H := by
  have hm := q.hm
  have hr := q.f.hr
  refine le_trans ?_ q.lo
  rw [Pencil.star_eq q.f,← Pencil.left_eq q.f.hm hr,R_eq hr]
  exact star_floor (x_pos q.f.hm)
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm))
    (Parameters.rec_pos (by omega)) (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr))
    (low_pos (by omega) (by omega)) (low_pos q.f.hm (by omega))
    ((Weights.upper (by omega) (by omega)).trans (by norm_num))

#print axioms star_floor
#print axioms Scene.variance_floor
end Erdos1020.Slice.Traces.Peak
