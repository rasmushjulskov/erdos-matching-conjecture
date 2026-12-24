import Erdos1020General.PeakClips

/-! Charge the linear variance only to parents at which the lower weight vanishes. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {S Y : Row n} {t : ℕ} {u : Fin n → ℝ} {a b d m₀ : ℝ} {U F : Row n → ℝ}

structure Parents (t : ℕ) (S : Row n) (U H : Row n → ℝ) : Prop where
  range : ∀ Y ∈ layer (t-1) S, 0 ≤ H Y ∧ H Y ≤ 1
  support : ∀ Y ∈ layer (t-1) S, 0 < H Y → ∀ i ∈ S \ Y, 0 ≤ U (insert i Y)

def charge (S : Row n) (t : ℕ) (u : Fin n → ℝ) :=
  inflation S.card t * dot (layer t S) (lin u) (lin u)

theorem charge_nn (ht : 1 ≤ t) (h : t < S.card) (u : Fin n → ℝ) :
    0 ≤ charge S t u :=
  mul_nonneg (inflation_pos ht h).le (EMC.Spec.nonneg ..)

theorem Parents.local_bound (w : Parents t S U H)
    (ht : 1 ≤ t) (h : t < S.card) (hy : Y ∈ layer (t-1) S) (z : lin u S = 0)
    (e : ∀ X ∈ layer t S, U X = m₀ + lin u X + F X) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -(a*b)*(time S.card t * condCov S Y (half (lin u) F) (neg U)) ≤
      ((a+b)*a*charge S t u)*(1-H Y) +
      ((a+b)*b*(9/16))*(time S.card t * condCov S Y F F) := by
  have ne : (S \ Y).Nonempty := card_pos.mp (by rw [extend_size ht h.le hy]; omega)
  have p := time_pos ht h.le
  have k := charge_nn ht h u
  rcases (w.range Y hy).1.eq_or_lt with h0|h0
  · have l := clipped_cov ne (fun i => U (insert i Y)) (fun i => lin u (insert i Y))
      (fun i => F (insert i Y)) m₀ (fun i hi => e _ (extended ht hy hi)) ha hb
    change -(a*b)*condCov S Y (half (lin u) F) (neg U) ≤
      ((a+b)*a)*condCov S Y (lin u) (lin u) + ((a+b)*b*(9/16))*condCov S Y F F at l
    have q : time S.card t * condCov S Y (lin u) (lin u) ≤ charge S t u :=
      lin_cap ht h hy z
    rw [← h0,sub_zero,mul_one]
    linarith only [mul_le_mul_of_nonneg_left l p.le,
      mul_le_mul_of_nonneg_left q (show 0 ≤ (a+b)*a by positivity)]
  have l : condCov S Y (half (lin u) F) (neg U) = 0 := by
    unfold condCov
    rw [pairCov]
    have zero (i) (hi : i ∈ S \ Y) : neg U (insert i Y) = 0 :=
      max_eq_right (neg_nonpos.mpr (w.support Y hy h0 i hi))
    have y : avg (S \ Y) (fun i => neg U (insert i Y)) = 0 :=
      (avg_congr zero).trans (avg_const ne _)
    have x : avg (S \ Y) (fun i => half (lin u) F (insert i Y)*neg U (insert i Y)) = 0 :=
      (avg_congr (fun i hi => by rw [zero i hi,mul_zero])).trans (avg_const ne _)
    rw [x,y,mul_zero,sub_zero]
  have r : 0 ≤ condCov S Y F F := pair_nn ne _
  have s := sub_nonneg.mpr (w.range Y hy).2
  rw [l,mul_zero,mul_zero]
  positivity

theorem Parents.bound (w : Parents t S U H)
    (ht : 1 ≤ t) (h : t < S.card) (z : lin u S = 0)
    (e : ∀ X ∈ layer t S, U X = m₀ + lin u X + F X) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -(a*b)*dot (layer t S) (grad t S (half (lin u) F)) (neg U) ≤
      ((a+b)*a)*(charge S t u * (1-avg (layer (t-1) S) H)) +
      ((a+b)*b)*(9/16 * dot (layer t S) (grad t S F) F) := by
  have g := avg_mono (A := layer (t-1) S) fun Y hy => w.local_bound ht h hy z e ha hb
  have ne : (layer (t-1) S).Nonempty := powersetCard_nonempty.mpr (by omega)
  simp only [avg_add,avg_mul_left,avg_sub,avg_const ne] at g
  rw [grad_avg ht h.le,grad_avg ht h.le]
  linarith only [g]

#print axioms Parents.local_bound
#print axioms Parents.bound
end Erdos1020.Slice.Traces.Peak
