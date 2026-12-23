import Erdos1020General.TriHarmonic

/-! Uniform placements of the labels in a fixed set of slots. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Uniform average over all placements. -/
def E (X : Equiv.Perm α → ℝ) : ℝ := (∑ π, X π) / Fintype.card (Equiv.Perm α)

/-- The labels placed on the slots `A`. -/
def pl (A : Finset α) (π : Equiv.Perm α) : Finset α := A.map π.toEmbedding

theorem E_congr {X Y : Equiv.Perm α → ℝ} (h : ∀ π, X π = Y π) : E X = E Y := by
  rw [funext h]

theorem E_add (X Y : Equiv.Perm α → ℝ) : E (fun π => X π + Y π) = E X + E Y := by
  simp only [E, sum_add_distrib, add_div]

theorem E_sub (X Y : Equiv.Perm α → ℝ) : E (fun π => X π - Y π) = E X - E Y := by
  simp only [E, sum_sub_distrib, sub_div]

theorem E_mul (a : ℝ) (X : Equiv.Perm α → ℝ) : E (fun π => a * X π) = a * E X := by
  simp only [E, ← mul_sum, mul_div_assoc]

theorem E_sum {ι : Type*} (s : Finset ι) (X : ι → Equiv.Perm α → ℝ) :
    E (fun π => ∑ i ∈ s, X i π) = ∑ i ∈ s, E (X i) := by
  simp only [E]
  rw [sum_comm, sum_div]

theorem E_const (a : ℝ) : E (fun _ : Equiv.Perm α => a) = a := by
  have h : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [E, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem E_nonneg {X : Equiv.Perm α → ℝ} (h : ∀ π, 0 ≤ X π) : 0 ≤ E X :=
  div_nonneg (sum_nonneg fun π _ => h π) (by positivity)

theorem E_mono {X Y : Equiv.Perm α → ℝ} (h : ∀ π, X π ≤ Y π) : E X ≤ E Y := by
  have := E_nonneg (X := fun π => Y π - X π) fun π => sub_nonneg.mpr (h π)
  rw [E_sub] at this; linarith

/-- Renaming the slots does not change an average. -/
theorem E_slots (σ : Equiv.Perm α) (X : Equiv.Perm α → ℝ) : E (fun π => X (π * σ)) = E X := by
  unfold E
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight σ) X

@[simp] theorem pl_mul (A : Finset α) (π σ : Equiv.Perm α) : pl A (π * σ) = pl (pl A σ) π := by
  unfold pl
  rw [map_map]
  rfl

@[simp] theorem card_pl (A : Finset α) (π : Equiv.Perm α) : (pl A π).card = A.card := card_map _

@[simp] theorem mem_pl {A : Finset α} {π : Equiv.Perm α} {i : α} : i ∈ pl A π ↔ π.symm i ∈ A := by
  simp [pl]

theorem apply_mem_pl {A : Finset α} {π : Equiv.Perm α} {i : α} : π i ∈ pl A π ↔ i ∈ A := by simp

theorem pl_insert (i : α) (A : Finset α) (π : Equiv.Perm α) :
    pl (insert i A) π = insert (π i) (pl A π) := map_insert _ _ _

theorem pl_erase (i : α) (A : Finset α) (π : Equiv.Perm α) :
    pl (A.erase i) π = (pl A π).erase (π i) := map_erase _ _ _

theorem pl_compl (A : Finset α) (π : Equiv.Perm α) : pl Aᶜ π = (pl A π)ᶜ := by
  ext i; simp

theorem pl_disjoint {A B : Finset α} (π : Equiv.Perm α) :
    Disjoint (pl A π) (pl B π) ↔ Disjoint A B := disjoint_map _

theorem pl_swap {A : Finset α} {i j : α} (h : i ∈ A ↔ j ∈ A) : pl A (Equiv.swap i j) = A := by
  ext x
  rw [mem_pl, Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs with a b
  · rw [a, h]
  · rw [b, h]
  · rfl

theorem sum_pl (A : Finset α) (π : Equiv.Perm α) (f : α → ℝ) :
    ∑ i ∈ pl A π, f i = ∑ i ∈ A, f (π i) := sum_map _ _ _

/-- Two labelings with the same fiber sizes differ by a renaming of the slots. -/
theorem align {γ : Type*} [DecidableEq γ] (t s : α → γ)
    (h : ∀ c, (univ.filter (t · = c)).card = (univ.filter (s · = c)).card) :
    ∃ σ : Equiv.Perm α, ∀ i, s (σ i) = t i := by
  have e (c : γ) : Nonempty ({i // t i = c} ≃ {i // s i = c}) := by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    exact h c
  exact ⟨Equiv.ofFiberEquiv fun c => (e c).some, fun i => Equiv.ofFiberEquiv_map _ i⟩

theorem align_pair {A B A' B' : Finset α} (a : A.card = A'.card) (b : B.card = B'.card)
    (i : (A ∩ B).card = (A' ∩ B').card) :
    ∃ σ : Equiv.Perm α, pl A σ = A' ∧ pl B σ = B' := by
  obtain ⟨σ, h⟩ := align (fun x => (decide (x ∈ A), decide (x ∈ B)))
    (fun x => (decide (x ∈ A'), decide (x ∈ B'))) (by
      have count (A B : Finset α) (p q : Bool) :
          (univ.filter fun x => (decide (x ∈ A), decide (x ∈ B)) = (p, q)).card =
          match p, q with
          | true, true => (A ∩ B).card
          | true, false => A.card - (A ∩ B).card
          | false, true => B.card - (A ∩ B).card
          | false, false => Fintype.card α - (A.card + B.card - (A ∩ B).card) := by
        cases p <;> cases q
        · rw [← card_union, ← card_compl]; congr 1; ext x; simp
        · rw [inter_comm, ← card_sdiff_of_subset inter_subset_left]; congr 1; ext x; simp [and_comm]
        · rw [← card_sdiff_of_subset inter_subset_left]; congr 1; ext x; simp
        · congr 1; ext x; simp
      rintro ⟨p, q⟩
      rw [count, count, a, b, i])
  refine ⟨σ, ?_, ?_⟩ <;> ext x
  · have := h (σ.symm x)
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq, decide_eq_decide] at this
    rw [mem_pl, this.1]
  · have := h (σ.symm x)
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq, decide_eq_decide] at this
    rw [mem_pl, this.2]

/-- Averages at pairs of slot sets depend only on the three sizes. -/
theorem E_pair (f g : Finset α → ℝ) {A B A' B' : Finset α} (a : A.card = A'.card)
    (b : B.card = B'.card) (i : (A ∩ B).card = (A' ∩ B').card) :
    E (fun π => f (pl A π) * g (pl B π)) = E (fun π => f (pl A' π) * g (pl B' π)) := by
  obtain ⟨σ, rfl, rfl⟩ := align_pair a b i
  rw [← E_slots σ]
  simp only [pl_mul]

/-- An average over the added slot. -/
theorem E_mean {S : Finset α} (hS : S.Nonempty) (X : α → Equiv.Perm α → ℝ) (a : ℝ)
    (h : ∀ i ∈ S, E (X i) = a) : E (fun π => (∑ i ∈ S, X i π) / S.card) = a := by
  have p : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp_rw [div_eq_inv_mul]
  rw [E_mul, E_sum, sum_congr rfl h, sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ p]

#print axioms E_pair
end Erdos1020.Tri
