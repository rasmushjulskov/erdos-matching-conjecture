import Erdos1020General.SignWitnessPrice

/-! The converse to the residual bound for constant, exact coefficients.
An extremal vector in the box attains the adjusted price, including the
lower bound on the variance coordinate. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.SignWitness
open Certificate

variable {n s : ℕ} {c v : Fin s} {B : Fin s → ℝ} {d : ℕ}

def endpoint (p : Fin s → C) (B : Fin s → ℝ) (j : Fin s) :=
  if (p j).center < 0 then -B j else B j

def peak (c v : Fin s) (d : ℕ) (p : Fin s → C) (B : Fin s → ℝ) (j : Fin s) :=
  if j = c then (1:ℝ) else
  if j = v ∧ (p v).top < 0 then 1/(d:ℝ) else endpoint p B j

theorem peak_const (p : Fin s → C) : peak c v d p B c = 1 := by simp [peak]

theorem peak_floor (ne : v ≠ c) (low : 1/(d:ℝ) ≤ B v) (p : Fin s → C) :
    1/(d:ℝ) ≤ peak c v d p B v := by
  by_cases h : (p v).center < 0
  · simp [peak,ne,h]
  simpa [peak,ne,endpoint,h] using low

theorem peak_abs (p : Fin s → C) (pos : ∀ j, 0 ≤ B j)
    (hi : 1 ≤ B c) (low : 1/(d:ℝ) ≤ B v) (j : Fin s) :
    |peak c v d p B j| ≤ B j := by
  rw [peak]
  split
  · next e => simpa [e] using hi
  split
  · next e => simpa only [e.1,abs_of_nonneg (by positivity : 0 ≤ 1/(d:ℝ))] using low
  unfold endpoint
  split <;> simp [abs_of_nonneg (pos j)]

theorem priced_at (ne : v ≠ c) (p : Fin s → C) (B : Fin s → ℝ) (d : ℕ) :
    ceiling c (chosen c v d p) B = ∑ j, (p j).val point * peak c v d p B j := by
  rw [← price_total]
  have atEnd (j : Fin s) : B j * |(p j).center| = (p j).val point * endpoint p B j := by
    rw [eval,endpoint]
    split
    · next e => rw [abs_of_neg e]; ring
    next e => rw [abs_of_nonneg (not_lt.mp e),mul_comm]
  unfold chosen
  split
  · next hv =>
    have e := shifted_value (l := 1/(d:ℝ)) (t := point) ne
      (peak_const (c := c) (v := v) (d := d) (B := B) p) p
    have low : peak c v d p B v = 1/(d:ℝ) := by
      rw [peak,ite_eq_right ne,ite_eq_left ⟨rfl,hv⟩]
    rw [low,sub_self,mul_zero,add_zero] at e
    rw [← e]
    apply sum_congr rfl
    intro j _
    by_cases hc : j = c
    · subst j; simp [price,peak_const]
    by_cases h : j = v
    · subst j; simp [price,shift,ne,Coeff.zero]
    rw [price,ite_eq_right hc,shift,ite_eq_right hc,ite_eq_right h,
      peak,ite_eq_right hc,ite_eq_right (fun k => h k.1)]
    exact atEnd j
  next hv =>
    apply sum_congr rfl
    intro j _
    by_cases hc : j = c
    · subst j; simp [price,peak_const]
    rw [price,ite_eq_right hc,peak,ite_eq_right hc,ite_eq_right (fun k => hv k.2)]
    exact atEnd j

theorem accept_box {w : Fin n → ℝ} {a : Fin n → Fin s → ℝ}
    (ne : v ≠ c) (pos : ∀ j, 0 ≤ B j) (hi : 1 ≤ B c) (low : 1/(d:ℝ) ≤ B v)
    (sign : ∀ y : Fin s → ℝ, y c = 1 → 1/(d:ℝ) ≤ y v →
      (∀ j, |y j| ≤ B j) → value w a y < 0) :
    accepted c v (1/(d:ℝ)) B (fun i => constant (w i))
      (fun i j => constant (a i j)) (fun _ _ => 0) combine := by
  let W := fun i => constant (w i)
  let A := fun i j => constant (a i j)
  let p := columns combine W A
  have neg := sign _ (peak_const p) (peak_floor ne low p) (peak_abs p pos hi low)
  have e := collect (collected compat W A) (peak c v d p B)
  simp only [W,A,eval,constant] at e
  change ceiling c (chosen c v d p) B + cost W (fun _ _ => 0) B < 0
  rw [priced_at ne]
  simpa only [cost,mul_zero,sum_const_zero,add_zero,eval,W,A,p,constant] using e.symm.trans_lt neg

#print axioms priced_at
#print axioms accept_box
end Erdos1020.Slice.SignWitness
