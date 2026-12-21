import Erdos1020General.LayerRatios

/-! A rational majorant for the weighted product of degree-two factors.
All estimates use the single parameter y = 1/t and z ≤ y/4 or y/3. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {m t n : ℕ} {b y z : ℝ}

theorem capA_le (y0 : 0 ≤ y) (y1 : y ≤ 1/2) (z1 : z ≤ y/4) :
    capA y z ≤ 1+18/7*y := by
  have g : (1-y/4)*(1-y/2) ≤ (1-z)*(1-2*z) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rw [capA,div_le_iff₀ (lt_of_lt_of_le
    (mul_pos (by linarith : 0 < 1-y/4) (by linarith : 0 < 1-y/2)) g)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity))
  linarith only [mul_nonneg (mul_nonneg y0 (by linarith : 0 ≤ 1-2*y))
    (by linarith : 0 ≤ 46-9*y)]

theorem capB_le (y0 : 0 ≤ y) (y1 : y ≤ 1/2) (z1 : z ≤ y/4) :
    capB y z ≤ 1-3/4*y ∧ capB y z ≤ (1-y)*(1+2/7*y) := by
  have p : 0 < 1-z := by linarith
  have a : 1-y/4 ≤ 1-z := by linarith
  rw [capB,div_le_iff₀ p,div_le_iff₀ p]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by linarith))
    nlinarith
  rw [mul_assoc]
  apply le_mul_of_one_le_right (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by positivity))
  nlinarith

theorem capC_le (y1 : y ≤ 1/2) (z0 : 0 ≤ z) : capC y z ≤ (1-y)*(1-2*y) :=
  div_le_self (mul_nonneg (by linarith) (by linarith)) (by linarith)

theorem product_four (y0 : 0 ≤ y) (y1 : y ≤ 1/2) (z0 : 0 ≤ z) (z1 : z ≤ y/4)
    (hb : 1/3 ≤ b) (bb : b ≤ 1) :
    blend b (capA y z) (capB y z)*blend b (capB y z) (capC y z) ≤ 1 := by
  have b0 : 0 ≤ b := by linarith
  have a := blend_mono b0 bb (capA_le y0 y1 z1) (capB_le y0 y1 z1).1
  have l := blend_mono b0 bb (capB_le y0 y1 z1).2 (capC_le y1 z0)
  have f : blend b (capA y z) (capB y z) ≤ 1+41/28*y := by
    refine a.trans ?_
    unfold blend
    linarith only [mul_le_mul_of_nonneg_right hb y0]
  have g : blend b (capB y z) (capC y z) ≤ (1-y)*(1-10/21*y) := by
    refine l.trans ?_
    unfold blend
    linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg y0 (by linarith : 0 ≤ 1-y))]
  have z : 0 ≤ blend b (capB y z) (capC y z) :=
    blend_nn b0 bb (div_nonneg (by linarith) (by linarith))
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  refine (mul_le_mul f g z (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show (1+41/28*y)*(1-y) ≤ 1+13/28*y by nlinarith)
    (by linarith : 0 ≤ 1-10/21*y)).trans ?_
  nlinarith

theorem product_three (y0 : 0 ≤ y) (y1 : y ≤ 1/2) (z0 : 0 ≤ z) (z1 : z ≤ y/3)
    (hb : 1/3 ≤ b) (bb : b ≤ 1) :
    blend b (capA y z) (capB y z)*blend b (capB y z) (capC y z) ≤ 9/4 := by
  have b0 : 0 ≤ b := by linarith
  have p : 0 < 1-z := by linarith
  have h : 0 < 1-2*z := by linarith
  have l : capA y z ≤ 27/10 := by
    rw [capA,div_le_iff₀ (mul_pos p h)]
    linarith only [y1,mul_le_mul (by linarith : 5/6 ≤ 1-z) (by linarith : 2/3 ≤ 1-2*z)
      (by norm_num) p.le]
  have u : capB y z ≤ 1 := (div_le_one p).mpr (by linarith)
  have v : capC y z ≤ 1 := (capC_le y1 z0).trans
    ((mul_le_of_le_one_right (by linarith) (by linarith)).trans (by linarith))
  have a : 0 ≤ blend b (capB y z) (capC y z) :=
    blend_nn b0 bb (div_nonneg (by linarith) p.le)
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  refine (mul_le_mul (blend_mono b0 bb l u) (blend_mono b0 bb u v) a
    (blend_nn b0 bb (by norm_num) (by norm_num))).trans ?_
  unfold blend
  linarith only [hb]

theorem product_two (y0 : 0 ≤ y) (y1 : y ≤ 1/2) :
    blend (1/2) (capA y (y/2)) (capB y (y/2)) *
      blend (1/2) (capB y (y/2)) (capC y (y/2)) ≤ 1 := by
  have a : 0 < 1-y/2 := by linarith
  have h : 0 < 1-y := by linarith
  have d : 0 < 1-2*(y/2) := by linarith
  rw [← sub_nonneg]
  have z : 0 ≤ y*(8-y*(14-y*(7-2*y))) := by
    refine mul_nonneg y0 (sub_nonneg.mpr ?_)
    have g : 14-y*(7-2*y) ≤ 14 := sub_le_self _ (mul_nonneg y0 (by linarith))
    exact (mul_le_mul_of_nonneg_left g y0).trans (by linarith)
  refine le_trans (b := y*(8-y*(14-y*(7-2*y)))/((2-y)^2*(y+2)))
    (div_nonneg z (by positivity)) (le_of_eq ?_)
  have p : 0 < 2-y := by linarith
  unfold blend capA capB capC
  field_simp
  ring

#print axioms product_two
#print axioms product_three
#print axioms product_four
end Erdos1020.Slice.TwoLayer
