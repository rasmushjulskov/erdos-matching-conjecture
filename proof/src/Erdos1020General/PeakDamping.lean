import Erdos1020General.PeakDecay
import Erdos1020General.PeakGradient

/-! Degree two leaves only the reciprocal population. The geometric decay covers every higher eigenvalue. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {P t j : ℕ} {x : ℝ} {S B : Row n} {u : Row n → ℝ}

theorem Steps.tail (s : Steps P r t x) (hj : 3 ≤ j) :
    ((j:ℝ)-2)^2 * Slice.factor P r t j ≤ x^2 * Slice.factor P r t 2 := by
  induction j, hj using Nat.le_induction with
  | base =>
    norm_num
    exact s.step 2 (by omega)
  | succ j h ih =>
    have e : (3:ℝ) ≤ j := by exact_mod_cast h
    apply le_trans (mul_le_mul_of_nonneg_left (s.quarter (by omega : 1 ≤ j)) (sq_nonneg _))
    rw [← mul_assoc,Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_right
      (by nlinarith : ((j:ℝ)+1-2)^2*(1/4) ≤ ((j:ℝ)-2)^2) (factor_nn ..)).trans ih

theorem Steps.error (s : Steps P r t x) (hj : 2 ≤ j) (jr : j ≤ r) :
    (1-level P j/2)^2 * Slice.factor P r t j ≤ x^2 * Slice.factor P r t 2 := by
  have p := s.room
  have hp : (0:ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  rcases hj.eq_or_lt with rfl|e
  · have d : 1-level P 2/2 = 1/(P:ℝ) := by
      unfold level
      push_cast
      field_simp
      ring
    rw [d]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s.floor 2) (factor_nn ..)
  have f : (j:ℝ) ≤ P := by exact_mod_cast (by omega : j ≤ P)
  have d : (3:ℝ) ≤ j := by exact_mod_cast e
  have l : 0 ≤ level P j :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) hp.le
  have h : level P j ≤ (j:ℝ) := by
    rw [level, div_le_iff₀ hp]
    nlinarith
  have a : (1-level P j/2)^2 ≤ ((j:ℝ)-2)^2 := by
    apply sq_le_sq'
    · linarith
    · linarith
  exact (mul_le_mul_of_nonneg_right a (factor_nn ..)).trans (s.tail e)

def damp (t : ℕ) (S : Row n) (u : Row n → ℝ) (X : Row n) :=
  u X - 1/2 * grad t S u X

theorem damp_symm (t : ℕ) (S : Row n) (u v : Row n → ℝ) :
    dot (layer t S) (damp t S u) v = dot (layer t S) (damp t S v) u := by
  unfold damp
  rw [sub,scale,sub,scale,grad_symm,comm _ u v]

theorem damp_inc (ht : 1 ≤ t) (h : 2*t ≤ S.card) (hu : Van S t j u)
    (hB : B ⊆ S) (hc : B.card ≤ j) :
    dot (layer t S) (damp t S u) (inc B) =
      (1-level S.card B.card/2) * dot (layer t S) u (inc B) := by
  unfold damp
  rw [sub,scale,grad_inc ht h hu hB hc]
  ring

theorem damp_van (ht : 1 ≤ t) (h : 2*t ≤ S.card) (hu : Van S t j u) :
    Van S t j (damp t S u) := by
  intro B hB hc
  rw [damp_inc ht h hu hB hc.le,hu _ hB hc,mul_zero]

#print axioms Steps.tail
#print axioms Steps.error
#print axioms damp_van
end Erdos1020.Slice.Traces.Peak
