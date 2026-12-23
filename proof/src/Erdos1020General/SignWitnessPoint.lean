import Erdos1020General.SignWitnessPrice

/-! The integer upper bound is exactly the sum from Certificate.accepted
times a positive common denominator. This proof includes nonzero radii. -/

open Finset
namespace Erdos1020.Slice.SignWitness
open Certificate

structure Data where
  D : ℕ
  w : ℕ → Z
  rs : List Factor
  a : Table

namespace Data
noncomputable section

def center (d : Data) {n s : ℕ} (i : Fin n) (j : Fin s) : ℝ :=
  (numAt i.val (atCol d.a j.val)).val / d.D

def radius (d : Data) {n s : ℕ} (i : Fin n) (j : Fin s) : ℝ :=
  (errAt i.val (atCol d.a j.val) : ℝ) / d.D

def W (d : Data) {n : ℕ} (i : Fin n) := constant (realVec n d.w i)
def A (d : Data) {n s : ℕ} (i : Fin n) (j : Fin s) := constant (d.center i j)

def covers (d : Data) {n s : ℕ} (a : Fin n → Fin s → ℝ) : Prop :=
  ∀ i j, |a i j - d.center i j| ≤ d.radius i j

theorem covers_center (d : Data) (n s : ℕ) :
    d.covers (d.center (n := n) (s := s)) := by
  intro i j
  rw [sub_self,abs_zero,radius]
  positivity

variable {n s l : ℕ} {d : Data} {c v : Fin s} {bs : List ℕ}
  {B : Fin s → ℝ}

theorem scaled_column (hD : 0 < (d.D:ℝ)) (n : ℕ) (j : Fin s) :
    (residual n d.w (atCol d.a j.val)).val =
      d.D * (columns combine (d.W (n := n)) d.A j).center := by
  rw [residual_val,← eval,collected compat,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [eval,W,A,constant,center]
  field_simp

theorem scaled_error (hD : 0 < (d.D:ℝ)) (n : ℕ) (j : Fin s) (b : ℝ) :
    b * error n d.w (atCol d.a j.val) =
      d.D * ∑ i : Fin n, (d.W i).norm * b * d.radius i j := by
  rw [error_val,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [norm,W,constant,radius]
  field_simp

theorem upper_val (hD : 0 < (d.D:ℝ)) (hl : 0 < (l:ℝ)) (hc : c.val = 0) (hv : v.val = 4)
    (len : bs.length = s) (hb : ∀ j : Fin s, B j = (bs[j.val]?.getD 0 : ℕ)) (n : ℕ) :
    (upper n d.w l d.a bs).val =
      (l:ℝ)*d.D * (ceiling c (chosen c v l (columns combine (d.W (n := n)) d.A)) B +
        cost (d.W (n := n)) d.radius B) := by
  have t := scaled_column hD n v
  rw [hv] at t
  rw [upper,scan_fin _ _ len,← price_total,cost,sum_comm (f := fun i j =>
    (d.W (n := n) i).norm * B j * d.radius i j),← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [charge_val hD hl hc hv t j (hb j) (scaled_column hD n j),mul_add,
    mul_assoc (l:ℝ) (B j),scaled_error hD n j]
  simp only [mul_assoc]

theorem accept (hD : 0 < d.D) (hl : 0 < l) (hc : c.val = 0) (hv : v.val = 4)
    (len : bs.length = s) (hb : ∀ j : Fin s, B j = (bs[j.val]?.getD 0 : ℕ))
    (h : (upper n d.w l d.a bs).negative = true) :
    accepted c v (1/l) B (d.W (n := n)) d.A d.radius combine := by
  have hD' : 0 < (d.D:ℝ) := by exact_mod_cast hD
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  rw [Z.negative_iff,upper_val hD' hl' hc hv len hb] at h
  exact neg_of_mul_neg_right h (mul_pos hl' hD').le

#print axioms scaled_column
#print axioms upper_val
#print axioms accept
end
end Data
end Erdos1020.Slice.SignWitness
