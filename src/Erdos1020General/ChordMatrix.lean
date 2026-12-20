import Erdos1020General.ChordProjection

/-! Quadratic forms for the four disjoint-average matrix tests, with
arbitrary lists of features and an optional increase of their covariance. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice

variable {ι α β : Type*} [Fintype ι]

def combo (w : ι → ℝ) (F : ι → β → ℝ) (x : β) := ∑ i, w i * F i x

def form (a b : ι → ℝ) (M : ι → ι → ℝ) := ∑ i, a i * ∑ j, b j * M i j

def MatrixBand (l h : ℝ) (R W Z : ι → ι → ℝ) : Prop :=
  (∀ a, Band l h (form a a R) (form a a W) (form a a Z)) ∧
  ∀ a b, 0 ≤ form a a R + 2 * form b a W + form b b Z

variable [DecidableEq α] [Fintype α] {r : ℕ}

def R (r : ℕ) (F : ι → Finset α → ℝ) (i j : ι) :=
  cov r (F i) (F j) - linearGram r (F i) (F j)

def W (r : ℕ) (F : ι → Finset α → ℝ) (i j : ι) :=
  ip r (D r (F i)) (F j) - linearGram r (F i) (F j)

def Z (r : ℕ) (F : ι → Finset α → ℝ) (i j : ι) :=
  ip r (D r (F i)) (D r (F j)) - linearGram r (F i) (F j)

def FourTests (r : ℕ) (F : ι → Finset α → ℝ) : Prop :=
  ∀ C, (∀ a, form a a (R r F) ≤ form a a C) →
    MatrixBand (lo r (Fintype.card α-r)) (hi r (Fintype.card α-r)) C (W r F) (Z r F)

theorem dot_combo (s : Finset β) (w : ι → ℝ) (F : ι → β → ℝ) (g : β → ℝ) :
    dot s (combo w F) g = ∑ i, w i * dot s (F i) g := by
  unfold combo
  rw [dot_sum univ s (fun i x => w i * F i x)]
  exact sum_congr rfl fun _ _ => scale _ _ _ _

theorem form_dot (s : Finset β) (a b : ι → ℝ) (F G : ι → β → ℝ) :
    form a b (fun i j => dot s (F i) (G j)) = dot s (combo a F) (combo b G) := by
  unfold form
  rw [dot_combo]
  refine sum_congr rfl fun i _ => ?_
  rw [comm s (F i), dot_combo]
  congr 1
  exact sum_congr rfl fun j _ => by rw [comm _ (G j)]

theorem form_block (s : Finset β) (a b : ι → ℝ) (F G : ι → β → ℝ) :
    0 ≤ form a a (fun i j => dot s (F i) (F j)) +
      2 * form b a (fun i j => dot s (G i) (F j)) +
        form b b (fun i j => dot s (G i) (G j)) := by
  rw [form_dot, form_dot, form_dot]
  have h := nonneg s (fun x => combo a F x + combo b G x)
  rw [add, comm _ (combo a F), comm _ (combo b G), add, add,
    comm _ (combo a F) (combo b G)] at h
  linarith only [h]

theorem MatrixBand.inflate {l h : ℝ} {M N P C : ι → ι → ℝ}
    (b : MatrixBand l h M N P) (hl : 0 ≤ l) (hu : 0 ≤ h) (e : ∀ a, form a a M ≤ form a a C) :
    MatrixBand l h C N P := by
  refine ⟨fun a => (b.1 a).inflate hl hu (e a), fun a t => ?_⟩
  linarith only [b.2 a t, e a]

omit [Fintype α] in
theorem van_combo {s : Finset α} (a : ι → ℝ) (F : ι → Finset α → ℝ)
    (h : ∀ i, Van s r 2 (F i)) : Van s r 2 (combo a F) := by
  intro B hB hc
  rw [dot_combo]
  exact sum_eq_zero fun i _ => by rw [h i B hB hc, mul_zero]

omit [Fintype α] in
theorem op_combo (s : Finset α) (a : ι → ℝ) (F : ι → Finset α → ℝ) (X : Finset α) :
    op r s (combo a F) X = combo a (fun i => op r s (F i)) X := by
  unfold op K avg combo
  rw [sum_comm]
  rw [sum_div, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_sum]; ring

theorem matrix_band (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α) (F : ι → Finset α → ℝ) :
    MatrixBand (lo r (Fintype.card α-r)) (hi r (Fintype.card α-r)) (R r F) (W r F) (Z r F) := by
  have hr' : 0 < r := by omega
  have hs : 2*r ≤ (univ : Finset α).card := by rwa [card_univ]
  let P i := rest r (F i)
  let Q i := Drest r (F i)
  have e₁ : R r F = fun i j => dot (space r α) (P i) (P j) :=
    funext fun i => funext fun j => (rest_pair hr' (by omega) _ _).symm
  have e₂ : W r F = fun i j => dot (space r α) (Q i) (P j) :=
    funext fun i => funext fun j => (first_pair hr' hn _ _).symm
  have e₃ : Z r F = fun i j => dot (space r α) (Q i) (Q j) :=
    funext fun i => funext fun j => (second_pair hr' hn _ _).symm
  rw [e₁, e₂, e₃]
  refine ⟨fun a => ?_, fun a b => form_block _ a b P Q⟩
  rw [form_dot, form_dot, form_dot]
  have h := higher hr hs _ (van_combo a P (fun i => van_rest hr' (by omega) (F i)))
  have e : ∀ X ∈ layer r univ, op r univ (combo a P) X = combo a Q X := by
    intro X hX
    rw [op_combo]
    exact sum_congr rfl fun i _ => congrArg (a i * ·) (op_rest hr' hn (F i) hX)
  rw [card_univ, dot_congr e (combo a P), dot_congr e (op r univ (combo a P)),
    comm _ (combo a Q) (op r univ (combo a P)), dot_congr e (combo a Q)] at h
  exact h

theorem four_tests (hr : 3 ≤ r) (hn : 2*r ≤ Fintype.card α) (F : ι → Finset α → ℝ) :
    FourTests r F := fun _ h =>
  (matrix_band hr hn F).inflate (lo_nonneg _ _) (hi_nonneg _ _) h

#print axioms matrix_band
#print axioms four_tests
end Erdos1020.Slice
