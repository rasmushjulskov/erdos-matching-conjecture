import Erdos1020General.TriTable

/-! The directions used in the space of a pair of disjoint rows. Each is an
average of harmonic functions at upper rows, so its inner products reduce to
the four values in `TriTable`. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] {r d e : ℕ} {c c' : Finset α → ℝ}

/-- Add a random slot outside `A`. -/
def T (A : Finset α) (c : Finset α → ℝ) (π : Equiv.Perm α) : ℝ :=
  (∑ i ∈ Aᶜ, L (insert i A) c π) / Aᶜ.card
/-- Add a random slot of `C` to `A`. -/
def P (A C : Finset α) (c : Finset α → ℝ) (π : Equiv.Perm α) : ℝ :=
  (∑ i ∈ C, L (insert i A) c π) / C.card
/-- Remove a random slot of `C`. -/
def U (C : Finset α) (c : Finset α → ℝ) (π : Equiv.Perm α) : ℝ :=
  (∑ i ∈ C, L (C.erase i) c π) / C.card

theorem E_mean_right {S : Finset α} (hS : S.Nonempty) (Y : Equiv.Perm α → ℝ)
    (X : α → Equiv.Perm α → ℝ) (a : ℝ) (h : ∀ i ∈ S, E (fun π => Y π * X i π) = a) :
    E (fun π => Y π * ((∑ i ∈ S, X i π) / S.card)) = a := by
  rw [← E_mean hS (fun i π => Y π * X i π) a h]
  refine E_congr fun π => ?_
  rw [mul_div_assoc', mul_sum]

theorem E_mean_two {S : Finset α} (hS : S.Nonempty) (Y X : α → Equiv.Perm α → ℝ) (a b : ℝ)
    (h : ∀ i ∈ S, E (fun π => Y i π * X i π) = a)
    (h' : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → E (fun π => Y i π * X k π) = b) :
    E (fun π => ((∑ i ∈ S, Y i π) / S.card) * ((∑ i ∈ S, X i π) / S.card)) =
      (a + (S.card - 1) * b) / S.card := by
  have p : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [E_congr (Y := fun π => (∑ i ∈ S, Y i π * ((∑ k ∈ S, X k π) / S.card)) / S.card)
    fun π => by rw [← sum_mul]; ring]
  refine E_mean hS _ _ fun i hi => ?_
  rw [E_congr (Y := fun π => (S.card:ℝ)⁻¹ * ∑ k ∈ S, Y i π * X k π)
    fun π => by rw [← mul_sum]; ring, E_mul, E_sum, ← add_sum_erase _ _ hi, h i hi,
    sum_congr rfl fun k hk => h' i hi k (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm,
    sum_const, card_erase_of_mem hi, nsmul_eq_mul, Nat.cast_sub hS.card_pos]
  push_cast; ring

section
variable (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r)
include hN hr

theorem T_eq (h : Harm d c) {A : Finset α} (hA : A.card + 1 = r) (π : Equiv.Perm α) :
    T A c π = (1 - d/(2*r)) * L A c π := by
  have p : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have q : ((3*r-1 : ℕ) : ℝ) - A.card - d = 2*r - d := by
    rw [Nat.cast_sub (by omega), ← hA]; push_cast; ring
  rw [T, L_insert h, out_card hN hr hA, hN, q]
  push_cast
  field_simp

theorem E_T (h' : Harm e c') {B : Finset α} (hB : B.card + 1 = r) (Y : Equiv.Perm α → ℝ) :
    E (fun π => Y π * T B c' π) = (1 - e/(2*r)) * E (fun π => Y π * L B c' π) := by
  rw [← E_mul]
  exact E_congr fun π => by rw [T_eq hN hr h' hB]; ring

variable (h : Harm d c) (h' : Harm e c') (hd : d ≤ r) (he : e ≤ r)
  {R X A B C : Finset α} (hR : R.card = r)
include h h' hd he hR

theorem LL (hX : X.card = r) : E (fun π => L X c π * L X c' π) = 1 * J c c' R R := by
  rw [one_mul]; exact J_diag c c' (by omega)

theorem LL_off (hX : X.card = r) (hC : C.card = r) (dis : Disjoint X C) :
    E (fun π => L X c π * L C c' π) = rho r e * J c c' R R :=
  J_off hN hr h' he hX hC hR dis

theorem LT_off (hX : X.card = r) (hB : B.card + 1 = r) (dis : Disjoint X B) :
    E (fun π => L X c π * T B c' π) = del r e * rho r e * J c c' R R := by
  rw [E_T hN hr h' hB, show E (fun π => L X c π * L B c' π) = _ from J_off_small hN hr h' he hX hB hR dis]
  unfold del; ring

theorem LT_in (hX : X.card = r) (hB : B.card + 1 = r) (sub : B ⊆ X) :
    E (fun π => L X c π * T B c' π) = del r e * J c c' R R := by
  obtain ⟨i, hi⟩ : (X \ B).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset sub]; omega
  obtain ⟨iX, iB⟩ := mem_sdiff.mp hi
  have hx : insert i B = X := eq_of_subset_of_card_le (insert_subset iX sub)
    (by rw [card_insert_of_notMem iB]; omega)
  have b := J_lower (c := c) (X := X) h' hB iB (by
    intro k hk
    rw [hx] at hk ⊢
    rw [inter_eq_right.mpr (erase_subset _ _), inter_eq_right.mpr sub, card_erase_of_mem hk]
    omega)
  rw [hx, J_diag c c' (X := X) (R := R) (by omega)] at b
  have p : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [E_T hN hr h' hB, show E (fun π => L X c π * L B c' π) = J c c' X B from rfl]
  unfold del
  field_simp
  linear_combination (2 * r - e : ℝ) * b

theorem TT (hB : B.card + 1 = r) : E (fun π => T B c π * T B c' π) = del r e * J c c' R R := by
  have ne : Bᶜ.Nonempty := by rw [← card_pos, out_card hN hr hB]; omega
  rw [E_congr fun π => mul_comm _ _]
  refine E_mean_right ne _ (fun i => L (insert i B) c) _ fun i hi => ?_
  rw [E_congr fun π => mul_comm _ _]
  exact LT_in hN hr h h' hd he hR (by rw [card_insert_of_notMem (mem_compl.mp hi)]; omega) hB
    (subset_insert _ _)

theorem TT_off (hA : A.card + 1 = r) (hB : B.card + 1 = r) (dis : Disjoint A B) :
    E (fun π => T A c π * T B c' π) = del r e ^ 2 * rho r e * J c c' R R := by
  obtain ⟨i, hi⟩ : (A ∪ B)ᶜ.Nonempty := by
    rw [← card_pos, card_compl, card_union_of_disjoint dis]; omega
  simp only [mem_compl, mem_union, not_or] at hi
  have dd : Disjoint A (insert i B) := disjoint_insert_right.mpr ⟨hi.1, dis⟩
  have cB : (insert i B).card = r := by rw [card_insert_of_notMem hi.2]; omega
  have b := J_lower (c := c) (X := A) h' hB hi.2 (by
    intro k hk
    rw [disjoint_iff_inter_eq_empty.mp dis,
      disjoint_iff_inter_eq_empty.mp (dd.mono_right (erase_subset _ _))])
  rw [J_comm (c := c) (c' := c') A (insert i B), J_off_small hN hr h hd cB hA hR dd.symm,
    J_comm (c := c') (c' := c) R R] at b
  have p : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have s : E (fun π => T A c π * T B c' π) = (1 - e/(2*r)) * ((1 - d/(2*r)) * J c c' A B) := by
    rw [E_T hN hr h' hB]
    congr 1
    rw [E_congr fun π => mul_comm _ _, E_T hN hr h hA, J_comm]
    rfl
  rw [s]
  rcases eq_or_ne d e with rfl | ne
  · unfold del
    field_simp at b ⊢
    linear_combination (2 * r - d : ℝ)^2 * b
  · rw [J_zero hN hr h h' hd he ne hR] at b ⊢
    have z : J c c' A B = 0 := by
      apply mul_left_cancel₀ p
      rw [b]; ring
    rw [z]; ring

/-- One common slot. -/
theorem LL_one (hX : X.card = r) (hC : C.card = r) (one : (X ∩ C).card = 1) :
    E (fun π => L X c π * L C c' π) = (2 * del r e - 1) * rho r e * J c c' R R :=
  J_one hN hr h' he hX hC hR one

theorem LP_off (hX : X.card = r) (hB : B.card + 1 = r) (hC : C.Nonempty) (dis : Disjoint X B)
    (d1 : Disjoint X C) (d2 : Disjoint B C) :
    E (fun π => L X c π * P B C c' π) = rho r e * J c c' R R := by
  refine E_mean_right hC _ (fun i => L (insert i B) c') _ fun i hi => ?_
  exact J_off hN hr h' he hX (by rw [card_insert_of_notMem (disjoint_right.mp d2 hi)]; omega) hR
    (disjoint_insert_right.mpr ⟨disjoint_right.mp d1 hi, dis⟩)

theorem TP_in (hB : B.card + 1 = r) (hC : C.Nonempty) (d2 : Disjoint B C) :
    E (fun π => T B c π * P B C c' π) = del r e * J c c' R R := by
  refine E_mean_right hC _ (fun i => L (insert i B) c') _ fun i hi => ?_
  have cB : (insert i B).card = r := by rw [card_insert_of_notMem (disjoint_right.mp d2 hi)]; omega
  rw [E_congr fun π => mul_comm _ _, LT_in hN hr h' h he hd hR cB hB (subset_insert _ _), J_comm]
  rcases eq_or_ne d e with rfl | ne
  · rfl
  · rw [J_zero hN hr h h' hd he ne hR]; ring

theorem TP_off (hA : A.card + 1 = r) (hB : B.card + 1 = r) (hC : C.Nonempty) (dis : Disjoint A B)
    (d1 : Disjoint A C) (d2 : Disjoint B C) :
    E (fun π => T A c π * P B C c' π) = del r e * rho r e * J c c' R R := by
  refine E_mean_right hC _ (fun i => L (insert i B) c') _ fun i hi => ?_
  have cB : (insert i B).card = r := by rw [card_insert_of_notMem (disjoint_right.mp d2 hi)]; omega
  rw [E_congr fun π => mul_comm _ _, LT_off hN hr h' h he hd hR cB hA
    (disjoint_insert_left.mpr ⟨disjoint_right.mp d1 hi, dis.symm⟩), J_comm]
  rcases eq_or_ne d e with rfl | ne
  · rfl
  · rw [J_zero hN hr h h' hd he ne hR]; ring

theorem LP_one (hC : C.card = r) (hB : B.card + 1 = r) (d2 : Disjoint B C) :
    E (fun π => L C c π * P B C c' π) = (2 * del r e - 1) * rho r e * J c c' R R := by
  have ne : C.Nonempty := by rw [← card_pos]; omega
  refine E_mean_right ne _ (fun i => L (insert i B) c') _ fun i hi => ?_
  refine J_one hN hr h' he hC (by rw [card_insert_of_notMem (disjoint_right.mp d2 hi)]; omega) hR ?_
  rw [inter_insert_of_mem hi, disjoint_iff_inter_eq_empty.mp d2.symm]; rfl

theorem PP (hB : B.card + 1 = r) (hC : C.Nonempty) (d2 : Disjoint B C) :
    E (fun π => P B C c π * P B C c' π) =
      ((1 + (C.card - 1) * sig r e) / C.card) * J c c' R R := by
  have cB (i) (hi : i ∈ C) : (insert i B).card = r := by
    rw [card_insert_of_notMem (disjoint_right.mp d2 hi)]; omega
  unfold P
  rw [E_mean_two hC (fun i => L (insert i B) c) (fun i => L (insert i B) c')
    (1 * J c c' R R) (sig r e * J c c' R R)]
  · ring
  · exact fun i hi => LL hN hr h h' hd he hR (cB i hi)
  · intro i hi k hk ne
    refine J_same hN hr h h' (cB i hi) (cB k hk) hR ?_
    have ni := disjoint_right.mp d2 hi
    have nk := disjoint_right.mp d2 hk
    rw [inter_insert_of_notMem (by simp [nk, ne.symm]), insert_inter_of_notMem ni, inter_self, hB]

theorem PP_off (hA : A.card + 1 = r) (hB : B.card + 1 = r) (hC : C.Nonempty) (dis : Disjoint A B)
    (d1 : Disjoint A C) (d2 : Disjoint B C) :
    E (fun π => P A C c π * P B C c' π) =
      (((2 * del r e - 1) + (C.card - 1)) / C.card) * rho r e * J c c' R R := by
  have cA (i) (hi : i ∈ C) : (insert i A).card = r := by
    rw [card_insert_of_notMem (disjoint_right.mp d1 hi)]; omega
  have cB (i) (hi : i ∈ C) : (insert i B).card = r := by
    rw [card_insert_of_notMem (disjoint_right.mp d2 hi)]; omega
  unfold P
  rw [E_mean_two hC (fun i => L (insert i A) c) (fun i => L (insert i B) c')
    ((2 * del r e - 1) * rho r e * J c c' R R) (rho r e * J c c' R R)]
  · ring
  · intro i hi
    refine J_one hN hr h' he (cA i hi) (cB i hi) hR ?_
    rw [← insert_inter_distrib, disjoint_iff_inter_eq_empty.mp dis]; rfl
  · intro i hi k hk ne
    refine J_off hN hr h' he (cA i hi) (cB k hk) hR ?_
    have ni := disjoint_right.mp d2 hi
    have nk := disjoint_right.mp d1 hk
    simp [nk, ni, ne.symm, dis]

theorem TU (hA : A.card + 1 = r) (hC : C.card = r+1) (d1 : Disjoint A C) :
    E (fun π => T A c π * U C c' π) = del r e * rho r e * J c c' R R := by
  have ne : C.Nonempty := by rw [← card_pos]; omega
  refine E_mean_right ne _ (fun i => L (C.erase i) c') _ fun i hi => ?_
  rw [E_congr fun π => mul_comm _ _, LT_off hN hr h' h he hd hR
    (by rw [card_erase_of_mem hi]; omega) hA (d1.symm.mono_left (erase_subset _ _)), J_comm]
  rcases eq_or_ne d e with rfl | ne
  · rfl
  · rw [J_zero hN hr h h' hd he ne hR]; ring

theorem UU (hC : C.card = r+1) :
    E (fun π => U C c π * U C c' π) = ((1 + r * sig r e) / (r+1)) * J c c' R R := by
  have ne : C.Nonempty := by rw [← card_pos]; omega
  have cC (i) (hi : i ∈ C) : (C.erase i).card = r := by rw [card_erase_of_mem hi]; omega
  unfold U
  rw [E_mean_two ne (fun i => L (C.erase i) c) (fun i => L (C.erase i) c')
    (1 * J c c' R R) (sig r e * J c c' R R)]
  · rw [hC]; push_cast; ring
  · exact fun i hi => LL hN hr h h' hd he hR (cC i hi)
  · intro i hi k hk ne
    refine J_same hN hr h h' (cC i hi) (cC k hk) hR ?_
    have x : C.erase i ∩ C.erase k = (C.erase k).erase i := by
      ext x; simp only [mem_inter, mem_erase]; tauto
    rw [x, card_erase_of_mem (mem_erase.mpr ⟨ne, hi⟩), cC k hk]; omega

theorem PU (hA : A.card + 1 = r) (hC : C.card = r+1) (d1 : Disjoint A C) :
    E (fun π => P A C c π * U C c' π) =
      ((1 + r * (2 * del r e - 1)) / (r+1)) * rho r e * J c c' R R := by
  have ne : C.Nonempty := by rw [← card_pos]; omega
  have cC (i) (hi : i ∈ C) : (C.erase i).card = r := by rw [card_erase_of_mem hi]; omega
  have cA (i) (hi : i ∈ C) : (insert i A).card = r := by
    rw [card_insert_of_notMem (disjoint_right.mp d1 hi)]; omega
  have da (k) : A ∩ C.erase k = ∅ :=
    disjoint_iff_inter_eq_empty.mp (d1.mono_right (erase_subset _ _))
  unfold P U
  rw [E_mean_two ne (fun i => L (insert i A) c) (fun i => L (C.erase i) c')
    (rho r e * J c c' R R) ((2 * del r e - 1) * rho r e * J c c' R R)]
  · rw [hC]; push_cast; ring
  · intro i hi
    refine J_off hN hr h' he (cA i hi) (cC i hi) hR ?_
    rw [disjoint_iff_inter_eq_empty, insert_inter_of_notMem (notMem_erase _ _), da]
  · intro i hi k hk ne
    refine J_one hN hr h' he (cA i hi) (cC k hk) hR ?_
    rw [insert_inter_of_mem (mem_erase.mpr ⟨ne, hi⟩), da]; rfl
end

#print axioms PU
#print axioms PP_off
end Erdos1020.Tri
