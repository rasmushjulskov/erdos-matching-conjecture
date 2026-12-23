import Erdos1020General.PeakResidual

/-! Optimize the product bound using the lower bound two fifths on the ratio of the two weights. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

def varianceRoot : ℝ := 1479/1250

theorem root_pos : 0 < varianceRoot := by norm_num [varianceRoot]
theorem root_bound : varianceRoot^2 ≤ 1+2/5 := by norm_num [varianceRoot]

private theorem mixed_scalar {A b C K V j J : ℝ}
    (b0 : 0 < b) (A0 : 0 ≤ A) (K0 : 0 < K) (cp : 2/5*K ≤ C)
    (jv : j ≤ V) (jp : 0 ≤ j) (test : 4*b^4*(C+K)*J^2 ≤ A^4*K*j) :
    -J ≤ (A/b)^2/(2*varianceRoot)*Real.sqrt V := by
  have t := mul_le_mul_of_nonneg_right root_bound K0.le
  have k : varianceRoot^2*K ≤ C+K := by linarith only [t,cp]
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k
    (by positivity : 0 ≤ 4*b^4)) (sq_nonneg J)
  have f := (z.trans test).trans (mul_le_mul_of_nonneg_left jv
    (by positivity : 0 ≤ A^4*K))
  have p := root_pos
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [neg_sq,mul_pow,Real.sq_sqrt (jp.trans jv)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*b^4*varianceRoot^2*K by positivity)
  calc
    _ = 4*b^4*(varianceRoot^2*K)*J^2 := by ring
    _ ≤ _ := f
    _ = _ := by field_simp; ring

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ}

namespace Block
variable (d : Block i m r g z b M T G H)
include d


theorem beta : 0 ≤ 2*upWeight m r-1 := by
  rw [upWeight]
  linarith only [d.p.cut.a1,d.p.band.B]

theorem prod_cross :
    -ip r (jump r G H) (Ordered.Sections.prod m r G H) ≤
      (upWeight m r/lowWeight (m+1) r)^2/(2*varianceRoot)*Real.sqrt (spread m r G H) := by
  let C := 2*upWeight m r-1
  let K := mean (r-1) H+C*excess r G H
  have a : 0 < 1-lowWeight (m+1) r := d.p.amin.trans_le (sub_le_sub_left d.p.band.both 1)
  have kp : 0 < K := by
    unfold K
    rw [d.q.o.densities.2]
    exact add_pos_of_pos_of_nonneg (mul_pos a d.u0) (mul_nonneg d.beta d.e0)
  have h : C ≤ upWeight (m+1) r := by
    have e := Low.ordered_weight d.q.f.hm d.q.f.hr
    unfold C upWeight
    linarith only [e,d.b0]
  have z : K ≤ 1-g.b := by
    unfold K
    rw [d.q.o.densities.2]
    apply le_trans _ (sub_le_sub_left d.p.band.b _)
    change _ ≤ upWeight (m+1) r
    linarith only [mul_le_mul_of_nonneg_right h d.e0]
  have cp : 2/5*K ≤ C := by
    unfold C upWeight
    linarith only [d.p.cut.a3,d.p.band.B,z]
  exact mixed_scalar d.b0 (up_nonneg d.q.f.hm (by have := d.q.f.hr; omega)) kp cp
    (jump_square d.q.f d.q.o) (nonneg ..) (norm d.q.f d.q.o d.beta kp)

end Block

end Test

#print axioms Test.Block.prod_cross
end Erdos1020.Slice.Traces.Peak
