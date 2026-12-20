import Erdos1020General.ChordMatrix

/-! Conditional extra randomness. A feature may depend on the choice of a
deleted point, a threshold, or any finite probability law varying with the
row. Disjoint averages condition on the row, covariances keep the full law. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {ι β γ : Type*} [Fintype ι]

def Positive (M : ι → ι → ℝ) : Prop := ∀ a, 0 ≤ form a a M

def expect [Fintype β] (p f : β → ℝ) : ℝ := ∑ y, p y * f y

variable {α : Type*} [Fintype α] [DecidableEq α] [Fintype β] {r : ℕ}

def cond (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ) (i : ι) (X : Finset α) :=
  expect (p X) (F i X)

def jointR (r : ℕ) (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ) (i j : ι) :=
  let f := cond p F
  avg (space r α) (fun X => expect (p X) (fun y => F i X y * F j X y)) -
    mean r (f i) * mean r (f j) - linearGram r (f i) (f j)

def Joint (r : ℕ) (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ) : Prop :=
  MatrixBand (lo r (Fintype.card α-r)) (hi r (Fintype.card α-r))
    (jointR r p F) (W r (cond p F)) (Z r (cond p F))

theorem Positive.sub_iff (M N : ι → ι → ℝ) :
    Positive (fun i j => M i j - N i j) ↔ ∀ a, form a a N ≤ form a a M := by
  simp only [Positive, form, mul_sub, sum_sub_distrib, sub_nonneg]

theorem Positive.outer (F : ι → ℝ) : Positive (fun i j => F i * F j) := by
  intro a
  unfold form
  simp_rw [mul_left_comm (a _) (F _) _, ← mul_sum, ← mul_assoc, ← sum_mul]
  exact mul_self_nonneg _

theorem Positive.smul {M : ι → ι → ℝ} (h : Positive M) {c : ℝ} (hc : 0 ≤ c) :
    Positive (fun i j => c * M i j) := by
  intro a
  have he : form a a (fun i j => c * M i j) = c * form a a M := by
    unfold form
    simp only [mul_left_comm (a _) c _, ← mul_sum]
  rw [he]
  exact mul_nonneg hc (h a)

theorem Positive.sum (s : Finset γ) (M : γ → ι → ι → ℝ) (h : ∀ x ∈ s, Positive (M x)) :
    Positive (fun i j => ∑ x ∈ s, M x i j) := by
  intro a
  have he : form a a (fun i j => ∑ x ∈ s, M x i j) = ∑ x ∈ s, form a a (M x) := by
    unfold form
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  exact sum_nonneg fun x hx => h _ hx a

theorem Positive.avg (s : Finset γ) (M : γ → ι → ι → ℝ) (h : ∀ x ∈ s, Positive (M x)) :
    Positive (fun i j => EMC.avg s (fun x => M x i j)) := by
  simp only [EMC.avg, div_eq_inv_mul]
  exact (Positive.sum s M h).smul (by positivity)

theorem positive_gram (s : Finset γ) (w : γ → ℝ) (F : ι → γ → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    Positive (fun i j => avg s (fun x => w x * (F i x * F j x))) :=
  Positive.avg s (fun x i j => w x * (F i x * F j x))
    (fun x hx => (Positive.outer (fun i => F i x)).smul (hw x hx))

theorem conditional_covariance {p : β → ℝ} (hp : ∀ y, 0 ≤ p y) (ht : ∑ y, p y = 1)
    (F : ι → β → ℝ) :
    Positive (fun i j => expect p (fun y => F i y * F j y) -
      expect p (F i) * expect p (F j)) := by
  let m i := expect p (F i)
  have he (i j : ι) :
      expect p (fun y => F i y * F j y) - expect p (F i) * expect p (F j) =
        ∑ y, p y * ((F i y - m i) * (F j y - m j)) := by
    have e₁ : ∑ y, p y * F i y = m i := rfl
    have e₂ : ∑ y, p y * F j y = m j := rfl
    have e (y : β) : p y * ((F i y - m i) * (F j y - m j)) =
        p y * (F i y * F j y) - p y * F i y * m j -
        p y * F j y * m i + p y * (m i * m j) := by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, ht, e₁, e₂]
    change _ - m i * m j = _
    unfold expect
    ring
  simp_rw [he]
  exact Positive.sum univ (fun y i j => p y * ((F i y - m i) * (F j y - m j)))
    (fun y _ => (Positive.outer (fun i => F i y - m i)).smul (hp y))

theorem joint (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α)
    (p : Finset α → β → ℝ) (F : ι → Finset α → β → ℝ)
    (hp : ∀ X ∈ space r α, ∀ y, 0 ≤ p X y) (ht : ∀ X ∈ space r α, ∑ y, p X y = 1) :
    Joint r p F := by
  apply four_tests hr hn (cond p F)
  apply (Positive.sub_iff _ _).mp
  unfold jointR R cov ip dot cond
  simp only [sub_sub_sub_cancel_right, ← avg_sub]
  exact Positive.avg (space r α)
    (fun X i j => expect (p X) (fun y => F i X y * F j X y) -
      expect (p X) (F i X) * expect (p X) (F j X))
    (fun X hX => conditional_covariance (hp X hX) (ht X hX) (fun i => F i X))

#print axioms positive_gram
#print axioms conditional_covariance
#print axioms joint
end Erdos1020.Slice
