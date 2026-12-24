import Erdos1020General.PeakRoots

/-! Total cost of a negative slack on the marked section. The estimate allows a vanishing tail. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {S : Row n} {t : ℕ} {u : Fin n → ℝ} {a b d m₀ : ℝ} {U F : Row n → ℝ}

def work (D : Family n) (U : Row n → ℝ) (m₀ : ℝ) :=
  dot D (neg U) (neg U) + m₀ * avg D (neg U)

theorem neg_product (s : ℝ) : max (-s) 0 * max (-s) 0 = -(s * max (-s) 0) := by
  rcases le_total (-s) 0 with h|h
  · rw [max_eq_right h]; ring
  rw [max_eq_left h]; ring

theorem work_eq (D : Family n) (U : Row n → ℝ) (m₀ : ℝ) :
    work D U m₀ = -dot D (fun X => U X-m₀) (neg U) := by
  have v (X) : neg U X * neg U X = (-1:ℝ)*(U X * neg U X) := by
    rw [neg,neg_product]
    ring
  rw [work,dot,avg_congr (fun X _ => v X),avg_mul_left,sub,dot,dot,avg_mul_left]
  ring

theorem work_split (ht : 1 ≤ t) (h : t < S.card) (z : lin u S = 0)
    (e : ∀ X ∈ layer t S, U X = m₀ + lin u X + F X) :
    work (layer t S) U m₀ =
      -dot (layer t S) (grad t S (half (lin u) F)) (neg U) -
        dot (layer t S) (damp t S F) (neg U) := by
  have q (X) (hx : X ∈ layer t S) : U X-m₀ = lin u X + F X := by
    rw [e X hx]; ring
  have k := dot_congr (fun X hx => grad_lin ht h hx z) (neg U)
  rw [work_eq,dot_congr q,add,grad_symm,comm _ (grad _ _ _) (half _ _)]
  unfold half damp
  rw [add,scale,comm _ (lin u) (grad _ _ _),← grad_symm _ _ (lin u),k,
    comm _ F (grad _ _ _),← grad_symm _ _ F,sub,scale]
  ring

theorem neg_cs {α : Type*} (D : Finset α) (f g : α → ℝ) :
    -dot D f g ≤ Real.sqrt (dot D f f) * Real.sqrt (dot D g g) := by
  have k := cs D (fun X => (-1:ℝ)*f X) g
  rw [scale,scale,comm _ f (fun X => (-1:ℝ)*f X),scale,neg_one_mul,neg_one_mul,neg_one_mul,neg_neg] at k
  exact k

theorem Parents.work_bound (w : Parents t S U H)
    (ht : 1 ≤ t) (h : t < S.card) (z : lin u S = 0)
    (e : ∀ X ∈ layer t S, U X = m₀ + lin u X + F X) (m : 0 ≤ m₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ca : charge S t u * (1-avg (layer (t-1) S) H) ≤ a^2)
    (cb : 9/16 * dot (layer t S) (grad t S F) F ≤ b^2)
    (cd : dot (layer t S) (damp t S F) (damp t S F) ≤ d^2) :
    work (layer t S) U m₀ ≤ (a+b+d)^2 := by
  have a0 : 0 ≤ avg (layer t S) (neg U) :=
    Draw.nonneg_average _ (fun _ _ => le_max_right _ _)
  have vn : dot (layer t S) (neg U) (neg U) ≤ work (layer t S) U m₀ :=
    le_add_of_nonneg_right (mul_nonneg m a0)
  have p := w.root ht h z e ha hb ca cb
  have q := (neg_cs (layer t S) (damp t S F) (neg U)).trans
    (mul_le_mul ((Real.sqrt_le_sqrt cd).trans_eq (Real.sqrt_sq hd))
      (Real.sqrt_le_sqrt vn) (Real.sqrt_nonneg _) hd)
  apply add_error ((EMC.Spec.nonneg ..).trans vn) (add_nonneg ha hb) hd
  linarith only [p,q,work_split ht h z e]

#print axioms work_eq
#print axioms work_split
#print axioms Parents.work_bound
end Erdos1020.Slice.Traces.Peak
