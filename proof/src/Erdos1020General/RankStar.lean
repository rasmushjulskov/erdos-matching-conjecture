import Erdos1020General.RankSlack
import Erdos1020General.PencilStar

/-! Bound the star cap using only the two coordinates that control the low region. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

theorem scalar_star_max {x y b B : ℝ} (hx : 0 < x) (h : x < 1)
    (hy : 0 < y) (k : y < 1) (hb : 0 < b) (hB : 0 < B) (h1 : B ≤ 1) :
    (1+x-2*x*y)*(1-y)*(1-B*x*y)^2 / ((1+x)*(1-x*y)*(1-y+b*y)^2) ≤
      (1-b*y/(1-y+b*y))^2/(1-y) := by
  have a := sub_pos.mpr k
  have d : 0 < 1-x*y := sub_pos.mpr ((mul_lt_of_lt_one_right hx k).trans h)
  have f : 1+x-2*x*y ≤ (1+x)*(1-x*y) := by
    linarith only [mul_nonneg (mul_pos hx hy).le (sub_nonneg.mpr h.le)]
  have l : B*x*y ≤ 1 := (mul_le_of_le_one_right (mul_pos hB hx).le k.le).trans
    ((mul_le_of_le_one_right hB.le h.le).trans h1)
  have s : (1-B*x*y)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ B*x*y by positivity) (sub_nonneg.mpr l),
      show 0 ≤ B*x*y by positivity]
  have z : 1-b*y/(1-y+b*y) = (1-y)/(1-y+b*y) := by field_simp; ring
  rw [z]
  calc
    _ ≤ (1+x)*(1-x*y)*(1-y)*1 / ((1+x)*(1-x*y)*(1-y+b*y)^2) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right f a.le) s (sq_nonneg _) (by positivity))
        (by positivity)
    _ = _ := by field_simp

theorem star_max (q : Scene m r M T G H) :
    energy m r G H ≤ 17/20 * ((1-eMin (m+1) r)^2/remR r) := by
  have hm := q.hm
  have hr := q.f.hr
  refine q.hi.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Pencil.star_eq q.f,← Pencil.left_eq q.f.hm hr,remR,R_eq hr]
  exact scalar_star_max (x_pos q.f.hm) (lt_of_le_of_lt (x_half q.f.hm) (by norm_num))
    (Parameters.rec_pos (by omega)) (Parameters.rec_lt (by omega))
    (low_pos (by omega) (by omega)) (low_pos q.f.hm (by omega))
    ((Weights.upper (by omega) (by omega)).trans (by norm_num))

#print axioms scalar_star_max
#print axioms star_max
end Erdos1020.Slice.Traces.Low
