import Erdos1020General.TriShift

/-! The exchange inequality for a row of the lower layer. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] {r d e : ℕ} {c : Finset α → ℝ}

theorem swap_sum (h : Harm d c) {A : Finset α} {j : α} (hj : j ∉ A) :
    ∑ i ∈ A, inc c (insert j (A.erase i)) =
      ((A.card : ℝ) + 1 - d) * inc c (insert j A) - inc c A := by
  have := h.sum_erase (insert j A)
  rw [sum_insert hj, erase_insert hj, card_insert_of_notMem hj] at this
  push_cast at this
  rw [← this, add_sub_cancel_left]
  exact sum_congr rfl fun i hi => by
    have ne : j ≠ i := by rintro rfl; exact hj hi
    rw [erase_insert_of_ne ne]

theorem lap_inc (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r) (h : Harm d c) {A : Finset α}
    (hA : A.card + 1 = r) : lap (inc c) A = 2*r^2*bet r d * inc c A := by
  have p : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have cA : (A.card : ℝ) = r - 1 := by rw [← hA]; push_cast; ring
  unfold lap
  rw [sum_comm]
  have one (j) (hj : j ∈ Aᶜ) : ∑ i ∈ A, (inc c A - inc c (insert j (A.erase i))) =
      r * inc c A - (r - d) * inc c (insert j A) := by
    rw [sum_sub_distrib, swap_sum h (mem_compl.mp hj), sum_const, nsmul_eq_mul, cA]; ring
  rw [sum_congr rfl one, sum_sub_distrib, ← mul_sum, ← mul_sum, h.sum_insert, sum_const, nsmul_eq_mul,
    out_card hN hr hA, hN, Nat.cast_sub (by omega), cA]
  unfold bet del; push_cast; field_simp; ring

theorem pl_one (X : Finset α) : pl X 1 = X := by ext; rw [mem_pl]; rfl

section
variable [LT α] (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r)
include hN hr

/-- The test function solving the exchange equation. -/
def sol (r : ℕ) (z : ℕ → Finset α → ℝ) (A : Finset α) : ℝ :=
  ∑ d ∈ Icc 1 r, (1 - d/(2*r)) / bet r d * inc (z d) A

theorem sol_shifted {g : Finset α → ℝ} {z : ℕ → Finset α → ℝ} (hz : ∀ d, Harm d (z d)) {m : ℝ}
    (ex : ∀ X : Finset α, X.card = r → ∀ π, g (pl X π) = m + ∑ d ∈ Icc 1 r, L X (z d) π)
    (sh : Sh r g) : Sh (r-1) (sol r z) := by
  have p : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have sh' : Sh (r-1+1) g := by rwa [show r-1+1 = r by omega]
  have su := sh'.lower
  refine shifted_of_lap (u := fun A => r * ∑ j ∈ Aᶜ, g (insert j A))
    (fun x y lt A hA hy hx => mul_le_mul_of_nonneg_left (su x y lt A hA hy hx) (by positivity))
    ⟨r * (2*r*m), fun A hA => ?_⟩
  have hA : A.card + 1 = r := by omega
  have l : lap (sol r z) A = ∑ d ∈ Icc 1 r, (1 - d/(2*r)) / bet r d * lap (inc (z d)) A := by
    unfold lap sol
    simp_rw [mul_sum]
    rw [sum_comm (s := Icc 1 r)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := Icc 1 r)]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  have gA (j) (hj : j ∈ Aᶜ) : g (insert j A) = m + ∑ d ∈ Icc 1 r, inc (z d) (insert j A) := by
    have := ex (insert j A) (by rw [card_insert_of_notMem (mem_compl.mp hj), hA]) 1
    simpa only [L, pl_one] using this
  rw [l, sum_congr rfl gA, sum_add_distrib, sum_const, out_card hN hr hA, sum_comm, nsmul_eq_mul]
  have cA : (A.card : ℝ) = r - 1 := by rw [← hA]; push_cast; ring
  push_cast
  rw [mul_add, add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_Icc] at hd
  have := (bet_pos hd.1 hd.2).ne'
  rw [lap_inc hN hr (hz d) hA, (hz d).sum_insert, hN, Nat.cast_sub (by omega), cA]
  push_cast; field_simp; ring
end

/-- Symmetrising an exchange of two slots. -/
theorem swap_ineq (f φ : Finset α → ℝ) (K : Equiv.Perm α → ℝ) {A : Finset α} {i j : α}
    (hi : i ∈ A) (hj : j ∉ A) (hK : ∀ π, K (π * Equiv.swap i j) = K π)
    (h : ∀ π, 0 ≤ (f (pl A π) - f (pl (insert j (A.erase i)) π)) *
      (φ (pl A π) - φ (pl (insert j (A.erase i)) π)) * K π) :
    0 ≤ E (fun π => f (pl A π) * K π * (φ (pl A π) - φ (pl (insert j (A.erase i)) π))) := by
  set A' := insert j (A.erase i)
  have s1 : pl A (Equiv.swap i j) = A' := by
    have := pl_insert i (A.erase i) (Equiv.swap i j)
    rw [insert_erase hi, Equiv.swap_apply_left, pl_swap (A := A.erase i) (by simp [hj])] at this
    exact this
  have s2 : pl A' (Equiv.swap i j) = A := by
    have := pl_symm A (Equiv.swap i j)
    rwa [Equiv.symm_swap, s1] at this
  have sy : E (fun π => f (pl A' π) * K π * (φ (pl A π) - φ (pl A' π))) =
      - E (fun π => f (pl A π) * K π * (φ (pl A π) - φ (pl A' π))) := by
    rw [← E_slots (Equiv.swap i j), neg_eq_neg_one_mul, ← E_mul]
    exact E_congr fun π => by rw [pl_mul, pl_mul, s1, s2, hK]; ring
  have t := E_nonneg h
  rw [E_congr (Y := fun π => f (pl A π) * K π * (φ (pl A π) - φ (pl A' π)) -
    f (pl A' π) * K π * (φ (pl A π) - φ (pl A' π))) fun π => by ring, E_sub, sy] at t
  linarith

section
variable (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r)
include hN hr

/-- The exchange inequality in slot form, with an extra factor `K`. -/
theorem lower_core (f : Finset α → ℝ) {z : ℕ → Finset α → ℝ} (hz : ∀ d, Harm d (z d))
    (K : Equiv.Perm α → ℝ) {A : Finset α} (hA : A.card + 1 = r) {j : α} (hj : j ∉ A)
    (hK : ∀ i ∈ A, ∀ π, K (π * Equiv.swap i j) = K π)
    (h : ∀ i ∈ A, ∀ π, 0 ≤ (f (pl A π) - f (pl (insert j (A.erase i)) π)) *
      (sol r z (pl A π) - sol r z (pl (insert j (A.erase i)) π)) * K π) :
    0 ≤ ∑ d ∈ Icc 1 r, (E (fun π => f (pl A π) * K π * T A (z d) π) -
      del r d * E (fun π => f (pl A π) * K π * L (insert j A) (z d) π)) / bet r d := by
  have p : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have cA : (A.card : ℝ) = r - 1 := by rw [← hA]; push_cast; ring
  have t : 0 ≤ ∑ i ∈ A, E (fun π => f (pl A π) * K π *
      (sol r z (pl A π) - sol r z (pl (insert j (A.erase i)) π))) :=
    sum_nonneg fun i hi => swap_ineq f _ K hi hj (hK i hi) (h i hi)
  rw [← E_sum] at t
  have e : E (fun π => ∑ i ∈ A, f (pl A π) * K π *
      (sol r z (pl A π) - sol r z (pl (insert j (A.erase i)) π))) =
      r * ∑ d ∈ Icc 1 r, (E (fun π => f (pl A π) * K π * T A (z d) π) -
      del r d * E (fun π => f (pl A π) * K π * L (insert j A) (z d) π)) / bet r d := by
    rw [E_congr (Y := fun π => ∑ d ∈ Icc 1 r, (r / bet r d) * (f (pl A π) * K π * T A (z d) π -
      del r d * (f (pl A π) * K π * L (insert j A) (z d) π))) fun π => ?_, E_sum, mul_sum]
    · refine sum_congr rfl fun d _ => ?_
      rw [E_mul, E_sub, E_mul]; ring
    · have one (d) : ∑ i ∈ A, (inc (z d) (pl A π) - inc (z d) (pl (insert j (A.erase i)) π)) =
          r * L A (z d) π - (r - d) * L (insert j A) (z d) π := by
        have s := swap_sum (hz d) (A := pl A π) (j := π j) (by simpa using hj)
        rw [sum_pl, card_pl, cA] at s
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, cA, L, L, pl_insert]
        simp only [pl_insert, pl_erase]
        rw [s]; ring
      unfold sol
      simp_rw [← sum_sub_distrib, ← mul_sum]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun d hd => ?_
      rw [mem_Icc] at hd
      have := (bet_pos hd.1 hd.2).ne'
      have hd' : (0:ℝ) < r := p
      simp_rw [← mul_sub]
      rw [← mul_sum, one d, T_eq hN hr (hz d) hA]
      unfold del; field_simp
  rw [e] at t
  exact nonneg_of_mul_nonneg_right t p
end
#print axioms lower_core
#print axioms sol_shifted
end Erdos1020.Tri
