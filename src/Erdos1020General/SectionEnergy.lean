import Erdos1020General.SectionMain
import Erdos1020General.PencilBoundary

/-! First and second moments of the linear projection. The product
field used to bound the remaining mixed term is centered. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

def linear (k r : ℕ) (G : Family n) (H : Row n → ℝ) := lin (label k r G H)
def tail (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  slack k r G H X - avgSlack k r G H - linear k r G H X
def prod (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (upperTest k r G H X-upWeight k r)/lowWeight (k+1) r * linear k r G H X - energy k r G H

variable (f : Frame k r M T)
include f

theorem L_mean (G : Family n) (H : Row n → ℝ) : mean r (linear k r G H) = 0 := by
  rw [linear,linear_mean f.within.le,lin,label_zero,mul_zero]

theorem L_sq (G : Family n) (H : Row n → ℝ) :
    ip r (linear k r G H) (linear k r G H) = energy k r G H := by
  have hr := f.hr
  rw [energy,variance_eq (by omega : 1 ≤ r) f.within (label_zero _ _ _ _)]
  simp only [ip,dot,linear,mean,sq]

theorem LT (G : Family n) (H : Row n → ℝ) :
    ip r (upperTest k r G H) (linear k r G H) = lowWeight (k+1) r * energy k r G H := by
  have hk := f.hm
  have hr := f.hr
  have e := scaled_energy hk (by omega) f.within G H
  rw [f.gram_test,cov,← linear,L_mean f,mul_zero,sub_zero,sq,mul_assoc] at e
  exact mul_left_cancel₀ (low_pos (by omega) (by omega)).ne' e

theorem LU (G : Family n) (H : Row n → ℝ) :
    ip r (slack k r G H) (linear k r G H) = energy k r G H := by
  have hk := f.hm
  have hr := f.hr
  have h := disjoint_lin (by omega : 1 ≤ r) f.room_all (upperTest k r G H) (label k r G H)
  have e : D r (upperTest k r G H) = fun X =>
      lowWeight (k+1) r * (slack k r G H X - avgSlack k r G H) :=
    funext (D_test hk (by omega) _ _)
  rw [e,cov,← linear,L_mean f,mul_zero,sub_zero,LT f] at h
  apply mul_left_cancel₀ (low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)).ne'
  rw [← h]
  have z : avg (space r (Fin n)) (linear k r G H) = 0 := L_mean f G H
  unfold ip dot
  simp only [mul_assoc,sub_mul,avg_mul_left,avg_sub,z,mul_zero,sub_zero]

theorem prod_mean (G : Family n) (H : Row n → ℝ) : mean r (prod k r G H) = 0 := by
  have hk := f.hm
  have hr := f.hr
  have b := low_pos (by omega : 2 ≤ k+1) (by omega : 2 ≤ r)
  have ne : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using f.within.le)
  have e := LT f G H
  have z := L_mean f G H
  unfold ip dot at e
  unfold mean at z ⊢
  unfold prod
  rw [avg_sub,avg_const ne]
  simp_rw [div_mul_eq_mul_div,div_eq_mul_inv]
  rw [avg_mul_right]
  simp_rw [sub_mul]
  rw [avg_sub,avg_mul_left,e,z]
  field_simp
  ring

#print axioms L_sq
#print axioms LT
#print axioms LU
#print axioms prod_mean
end Erdos1020.Slice.Ordered.Sections
