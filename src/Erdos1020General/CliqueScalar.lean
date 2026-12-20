import Erdos1020General.WeightFour
import Erdos1020General.CertWindow

/-! A rational relaxation of the density test. It suffices to check
the signs for three, four, and at least five marks separately. -/

noncomputable section
namespace Erdos1020.Slice.Weights
variable {m r : ℕ}

def testAt (M y a A B d D : ℝ) : Prop :=
  a*(1-a) < (1-1/M*y)*(1+1/M)*A^2*(1-(33/125)/a) +
    B^2*y*a*(1-33/125) + ((M-y)*A-D)*d

theorem scalar {M y a A B d D b t e h : ℝ}
    (m : 3 ≤ M) (yl : 0 ≤ y) (yu : y ≤ 1/3)
    (pa : 1/2 ≤ a) (pA : 1/2 ≤ A) (pB : 0 ≤ B)
    (lo : 0 ≤ d) (hi : D ≤ 1/10)
    (ba : a ≤ 1-b) (tA : A ≤ 1-t) (tB : B ≤ t)
    (dl : d ≤ t-b) (du : t-b ≤ D)
    (test : testAt M y a A B d D)
    (eu : e < 1) (he : h = (1-b)*(1-e))
    (cond : (1-1/M*y)*(1+1/M)*(1-t)^2*e +
      t^2*(1-(1-y)*(1-1/M*y))*(1-b)*(1-h) +
      ((M-y)*(1-t+(t-b)*(1-e))-(t-b)*e)*(t-b) ≤ (1-b)*b) :
    33/125 < h := by
  by_contra! hsmall
  have ap : 0 < a := by linarith
  have al : 0 < A := by linarith
  have mp : 0 < M := by linarith
  have dp := lo.trans dl
  have xy : 0 ≤ 1/M*y := by positivity
  have xy' : 1/M*y ≤ 1 :=
    (mul_le_of_le_one_left yl (by rw [div_le_iff₀ mp]; linarith)).trans (by linarith)
  have l : 1-33/125/a ≤ e := by
    rw [sub_le_comm,le_div_iff₀ ap]
    linarith only [he,hsmall,mul_le_mul_of_nonneg_right ba (sub_nonneg.mpr eu.le)]
  have lp : 0 ≤ 1-33/125/a := sub_nonneg.mpr ((div_le_iff₀ ap).mpr (by linarith))
  have ul : a*(1-a) ≥ (1-b)*b := by
    linarith only [mul_nonneg (sub_nonneg.mpr ba) (by linarith : 0 ≤ a-b)]
  have l1 : (1-1/M*y)*(1+1/M)*A^2*(1-33/125/a) ≤
      (1-1/M*y)*(1+1/M)*(1-t)^2*e :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ al.le tA 2)
      (mul_nonneg (sub_nonneg.mpr xy') (by positivity))) l lp
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr xy') (by positivity)) (sq_nonneg _))
  have inner : y ≤ 1-(1-y)*(1-1/M*y) := by
    linarith only [mul_nonneg (by linarith : 0 ≤ 1-y) xy]
  have l2 : B^2*y*a*(1-33/125) ≤ t^2*(1-(1-y)*(1-1/M*y))*(1-b)*(1-h) := by
    have j := mul_le_mul (pow_le_pow_left₀ pB tB 2) inner yl (sq_nonneg _)
    have j' := mul_le_mul j ba ap.le (mul_nonneg (sq_nonneg _) (yl.trans inner))
    exact mul_le_mul j' (sub_le_sub_left hsmall 1) (by norm_num)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (yl.trans inner)) (ap.le.trans ba))
  have body : 0 ≤ (M-y)*A-D := by
    linarith only [hi,mul_le_mul (by linarith : 8/3 ≤ M-y) pA (by norm_num) (by linarith)]
  have l3 : ((M-y)*A-D)*d ≤ ((M-y)*(1-t+(t-b)*(1-e))-(t-b)*e)*(t-b) := by
    have price : (M-y)*A-D ≤ (M-y)*(1-t+(t-b)*(1-e))-(t-b)*e :=
      sub_le_sub (mul_le_mul_of_nonneg_left
        (tA.trans (le_add_of_nonneg_right (mul_nonneg dp (sub_nonneg.mpr eu.le)))) (by linarith))
        ((mul_le_of_le_one_right dp eu.le).trans du)
    exact mul_le_mul price dl lo (body.trans price)
  exact (not_lt.mpr ((add_le_add (add_le_add l1 l2) l3).trans (cond.trans ul))) test

theorem sign_three {y : ℝ} (yu : y ≤ 1/3) :
    testAt 3 y (37/64) (5/9) (3/7) (21/1000) (4/9-39/100) := by
  unfold testAt
  linarith

theorem sign_four {y : ℝ} (yu : y ≤ 1/3) :
    testAt 4 y (1-256/625) (37/64) (1/3) (1/(6*4*(4+1))) (9/100) := by
  unfold testAt
  linarith

def aMin (M : ℝ) := 1-linear (1/M)
def bigMin (M : ℝ) := 1-46/125-23/(100*M)

set_option maxHeartbeats 800000 in
theorem sign_many (hm : 5 ≤ m) (hr : 3 ≤ r) :
    testAt m (1/r) (aMin m) (bigMin m) (1/3) (1/(6*m*(m+1))) (9/100) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hr
  have am : aMin (5+(j:ℝ)) = (372+79*(j:ℝ))/(125*(5+j)) := by
    rw [aMin,linear]
    field_simp
    ring
  unfold testAt
  push_cast
  rw [am,bigMin]
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity

#print axioms scalar
#print axioms sign_many
end Erdos1020.Slice.Weights
