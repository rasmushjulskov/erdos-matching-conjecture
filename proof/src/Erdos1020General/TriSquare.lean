import Erdos1020General.TriDirections

/-! Completing the square for a sum of directions over all positive degrees. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] {r d e : ℕ} {c c' : Finset α → ℝ}

theorem Harm.smul (a : ℝ) (h : Harm d c) : Harm d (a • c) := by
  have := Harm.comb (univ : Finset (Fin 1)) (fun _ => a) (c := fun _ => c) fun _ _ => h
  simpa [Pi.smul_def] using this

theorem Harm.add (h : Harm d c) (h' : Harm d c') : Harm d (c + c') := by
  have := Harm.comb (univ : Finset (Fin 2)) (fun _ => 1) (c := ![c, c']) fun i _ => by
    fin_cases i <;> assumption
  simpa [Fin.sum_univ_two, Pi.add_def] using this

omit [Fintype α] [DecidableEq α] in
theorem inc_add (X : Finset α) : inc (c + c') X = inc c X + inc c' X := by
  simp [inc, sum_add_distrib]
omit [Fintype α] [DecidableEq α] in
theorem inc_smul (a : ℝ) (X : Finset α) : inc (a • c) X = a * inc c X := by
  simp [inc, mul_sum]
theorem L_add (X : Finset α) (π : Equiv.Perm α) : L X (c + c') π = L X c π + L X c' π := inc_add _
theorem L_smul (a : ℝ) (X : Finset α) (π : Equiv.Perm α) : L X (a • c) π = a * L X c π :=
  inc_smul a _

/-- Constants. -/
def one0 : Finset α → ℝ := fun J => if J = ∅ then 1 else 0
theorem inc_one0 (X : Finset α) : inc one0 X = 1 := by simp [inc, one0]
theorem harm_one0 : Harm 0 (one0 : Finset α → ℝ) := by
  refine ⟨fun J hJ => ?_, fun K => ?_⟩
  · rw [Ne, card_eq_zero] at hJ; simp [one0, hJ]
  · unfold Tri.down one0
    exact sum_eq_zero fun i _ => by simp

theorem E_square {κ : Type*} [Fintype κ] (s : Finset ℕ) (F : ℕ → κ → Equiv.Perm α → ℝ)
    (g : ℕ → κ → κ → ℝ)
    (h : ∀ d ∈ s, ∀ k l, E (fun π => F d k π * F d l π) = g d k l)
    (z : ∀ d ∈ s, ∀ e ∈ s, d ≠ e → ∀ k l, E (fun π => F d k π * F e l π) = 0) :
    E (fun π => (∑ d ∈ s, ∑ k, F d k π)^2) = ∑ d ∈ s, ∑ k, ∑ l, g d k l := by
  rw [E_congr (Y := fun π => ∑ d ∈ s, ∑ e ∈ s, ∑ k, ∑ l, F d k π * F e l π) fun π => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_mul_sum ..]
  rw [E_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [E_sum, sum_eq_single_of_mem d hd]
  · simp_rw [E_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => h d hd k l
  · intro e he ne
    simp_rw [E_sum]
    exact sum_eq_zero fun k _ => sum_eq_zero fun l _ => z d hd e he ne.symm k l

theorem complete (q F : Equiv.Perm α → ℝ) (hq : ∀ π, q π ^ 2 = q π) (hF : E F = 0)
    {Q i : ℝ} (hQ : 0 < Q) (hi : 4 * Q * i = 1) :
    0 ≤ Q * (E q - E q ^ 2) + E (fun π => q π * F π) + i * E (fun π => F π ^ 2) := by
  have p : 0 ≤ E (fun π => Q * (q π - E q + 2 * i * F π)^2) :=
    E_nonneg fun π => by positivity
  have e : E (fun π => Q * (q π - E q + 2 * i * F π)^2) =
      Q * (E q - E q ^ 2) + E (fun π => q π * F π) + i * E (fun π => F π ^ 2) := by
    rw [E_congr (Y := fun π => (((Q * (1 - 2 * E q)) * q π + Q * E q ^ 2) +
        (1 * (q π * F π) + (- E q) * F π)) + i * F π ^ 2) fun π => by
      linear_combination Q * hq π + (q π * F π - E q * F π + i * F π ^ 2) * hi]
    simp only [E_add, E_mul, E_const, hF]
    ring
  exact e ▸ p

section
variable (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r)
include hN hr

theorem E_L_upper (h : Harm d c) (h0 : 1 ≤ d) (hd : d ≤ r) {X : Finset α} (hX : X.card = r) :
    E (L X c) = 0 := by
  have := J_zero hN hr h harm_one0 hd (Nat.zero_le _) (by omega) hX
  rw [← this]
  exact E_congr fun π => by rw [L, L, inc_one0, mul_one]

theorem E_T_zero (h : Harm d c) (h0 : 1 ≤ d) (hd : d ≤ r) {B : Finset α} (hB : B.card + 1 = r) :
    E (T B c) = 0 := by
  have ne : Bᶜ.Nonempty := by rw [← card_pos, out_card hN hr hB]; omega
  exact E_mean ne _ _ fun i hi => E_L_upper hN hr h h0 hd (by
    rw [card_insert_of_notMem (mem_compl.mp hi)]; omega)

theorem E_P_zero (h : Harm d c) (h0 : 1 ≤ d) (hd : d ≤ r) {B C : Finset α} (hB : B.card + 1 = r)
    (hC : C.Nonempty) (dis : Disjoint B C) : E (P B C c) = 0 :=
  E_mean hC _ _ fun i hi => E_L_upper hN hr h h0 hd (by
    rw [card_insert_of_notMem (disjoint_right.mp dis hi)]; omega)

theorem E_U_zero (h : Harm d c) (h0 : 1 ≤ d) (hd : d ≤ r) {C : Finset α} (hC : C.card = r+1) :
    E (U C c) = 0 := by
  have ne : C.Nonempty := by rw [← card_pos]; omega
  exact E_mean ne _ _ fun i hi => E_L_upper hN hr h h0 hd (by
    rw [card_erase_of_mem hi]; omega)
end
#print axioms complete
#print axioms E_square
end Erdos1020.Tri
