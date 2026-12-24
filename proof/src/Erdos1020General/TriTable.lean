import Erdos1020General.TriGram

/-! Four inner products at `3*r-1` slots, and orthogonality between degrees. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] {r d e : ℕ} {c c' : Finset α → ℝ}

def rho (r d : ℕ) : ℝ := (-1)^d * r.choose d / (2*r-1).choose d
def del (r d : ℕ) : ℝ := (1 - d/r) * (1 - d/(2*r))
def sig (r d : ℕ) : ℝ := (2*r*del r d - 1) / (2*r-1)

theorem J_diag (c c' : Finset α → ℝ) {X R : Finset α} (h : X.card = R.card) :
    J c c' X X = J c c' R R := J_eq _ _ h h (by rw [inter_self, inter_self, h])

/-- One added slot. -/
theorem J_lower (h : Harm e c') {X Y : Finset α} {i : α} (hY : Y.card + 1 = r) (hi : i ∉ Y)
    (inv : ∀ k ∈ insert i Y, (X ∩ (insert i Y).erase k).card = (X ∩ Y).card) :
    (r : ℝ) * J c c' X Y = (r - e) * J c c' X (insert i Y) := by
  have er := J_erase (c := c) h X (insert i Y)
  have k1 := card_insert_of_notMem hi
  have same (k) (hk : k ∈ insert i Y) : J c c' X ((insert i Y).erase k) = J c c' X Y :=
    J_eq _ _ rfl (by rw [card_erase_of_mem hk, k1]; rfl) (inv k hk)
  rw [sum_congr rfl same, sum_const, nsmul_eq_mul, k1, hY] at er
  exact er

section
variable (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r)
include hN hr

theorem out_card {Y : Finset α} (hY : Y.card + 1 = r) : Yᶜ.card = 2*r := by
  rw [card_compl]; omega

/-- From one common `(r-1)`-set to its extension. -/
theorem J_small (h : Harm d c) (h' : Harm e c') {R A : Finset α} (hR : R.card = r) (hA : A.card + 1 = r) :
    ((2*r - d : ℝ)) * J c c' A A = 2 * (r - e) * J c c' R R := by
  have oc := out_card hN hr hA
  obtain ⟨i, hi⟩ : Aᶜ.Nonempty := by rw [← card_pos]; omega
  have hi := mem_compl.mp hi
  have a := J_insert (c := c') h A A
  have same (k) (hk : k ∈ Aᶜ) : J c' c A (insert k A) = J c c' (insert i A) A := by
    rw [J_comm]
    have := mem_compl.mp hk
    refine J_eq _ _ (by simp [hi, this]) rfl (by simp [inter_eq_right.mpr (subset_insert _ A)])
  rw [sum_congr rfl same, sum_const, oc, nsmul_eq_mul, J_comm A A, hN] at a
  have b := J_lower (c := c) (X := insert i A) h' hA hi (by
    intro k hk
    rw [inter_eq_right.mpr (erase_subset _ _), inter_eq_right.mpr (subset_insert _ _),
      card_erase_of_mem hk, card_insert_of_notMem hi]; rfl)
  rw [J_diag c c' (X := insert i A) (R := R) (by rw [card_insert_of_notMem hi]; omega)] at b
  have q : ((3*r-1 : ℕ) : ℝ) - A.card - d = 2*r - d := by
    rw [Nat.cast_sub (by omega), ← hA]; push_cast; ring
  rw [q] at a
  push_cast at a
  linear_combination -a + 2 * b

theorem J_zero (h : Harm d c) (h' : Harm e c') (hd : d ≤ r) (he : e ≤ r) (ne : d ≠ e)
    {R : Finset α} (hR : R.card = r) : J c c' R R = 0 := by
  obtain ⟨i, hi⟩ : R.Nonempty := by rw [← card_pos]; omega
  have hA : (R.erase i).card + 1 = r := by rw [card_erase_add_one hi, hR]
  have a := J_small hN hr h h' hR hA
  have b := J_small hN hr h' h hR hA
  rw [J_comm (c := c') (c' := c), J_comm (c := c') (c' := c)] at b
  have p : ((d:ℝ) - e) * (3*r - d - e) * J c c' R R = 0 := by
    linear_combination (-1/2) * ((2*r - e : ℝ) * a - (2*r - d : ℝ) * b)
  have p1 : (d:ℝ) - e ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  have p2 : (0:ℝ) < 3*r - d - e := by
    have : (d:ℝ) ≤ r := by exact_mod_cast hd
    have : (e:ℝ) ≤ r := by exact_mod_cast he
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  exact (mul_eq_zero.mp p).resolve_left (mul_ne_zero p1 p2.ne')

theorem J_off (h' : Harm e c') (he : e ≤ r) {X Y R : Finset α} (hX : X.card = r) (hY : Y.card = r)
    (hR : R.card = r) (dis : Disjoint X Y) : J c c' X Y = rho r e * J c c' R R := by
  have j := J_disjoint (c := c) h' X (r-1) Y dis (by omega)
  rw [hN, hX, hY, show 3*r-1-r = 2*r-1 by omega,
    J_diag c c' (X := X) (R := R) (by omega)] at j
  have p : ((2*r-1).choose e : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  unfold rho
  field_simp
  linear_combination j

theorem J_off_small (h' : Harm e c') (he : e ≤ r) {X B R : Finset α} (hX : X.card = r)
    (hB : B.card + 1 = r) (hR : R.card = r) (dis : Disjoint X B) :
    J c c' X B = (1 - e/r) * rho r e * J c c' R R := by
  obtain ⟨i, hi⟩ : (X ∪ B)ᶜ.Nonempty := by
    rw [← card_pos, card_compl, card_union_of_disjoint dis]; omega
  simp only [mem_compl, mem_union, not_or] at hi
  have dd : Disjoint X (insert i B) := disjoint_insert_right.mpr ⟨hi.1, dis⟩
  have b := J_lower (c := c) (X := X) h' hB hi.2 (by
    intro k hk
    rw [disjoint_iff_inter_eq_empty.mp dis,
      disjoint_iff_inter_eq_empty.mp (dd.mono_right (erase_subset _ _))])
  rw [J_off hN hr h' he hX (by rw [card_insert_of_notMem hi.2]; omega) hR dd] at b
  have p : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  field_simp
  linear_combination b

/-- Two upper rows meeting in one slot. -/
theorem J_one (h' : Harm e c') (he : e ≤ r) {X Y R : Finset α} (hX : X.card = r) (hY : Y.card = r)
    (hR : R.card = r) (one : (X ∩ Y).card = 1) :
    J c c' X Y = (2 * del r e - 1) * rho r e * J c c' R R := by
  obtain ⟨i, hi⟩ := card_eq_one.mp one
  have mi : i ∈ X ∩ Y := by rw [hi]; exact mem_singleton_self i
  obtain ⟨iX, iY⟩ := mem_inter.mp mi
  let B := Y.erase i
  have hB : B.card + 1 = r := by rw [card_erase_add_one iY, hY]
  have dis : Disjoint X B := by
    rw [disjoint_left]; intro k hk hk'
    obtain ⟨a, b⟩ := mem_erase.mp hk'
    have : k ∈ X ∩ Y := mem_inter.mpr ⟨hk, b⟩
    rw [hi, mem_singleton] at this
    exact a this
  have ins := J_insert (c := c) h' X B
  have hc : Bᶜ = X ∪ (X ∪ B)ᶜ := by
    ext k; simp only [mem_compl, mem_union, not_or]
    have : k ∈ X → k ∉ B := fun m => disjoint_left.mp dis m
    tauto
  have rest : (X ∪ B)ᶜ.card = r := by
    rw [card_compl, card_union_of_disjoint dis]; omega
  have ds : Disjoint X (X ∪ B)ᶜ := by
    rw [disjoint_left]; intro k hk hk'
    exact (mem_compl.mp hk') (mem_union_left _ hk)
  have s1 (k) (hk : k ∈ X) : J c c' X (insert k B) = J c c' X Y := by
    have nk := disjoint_left.mp dis hk
    refine J_eq _ _ rfl (by rw [card_insert_of_notMem nk]; omega) ?_
    rw [one, inter_insert_of_mem hk, disjoint_iff_inter_eq_empty.mp dis]; rfl
  have s2 (k) (hk : k ∈ (X ∪ B)ᶜ) : J c c' X (insert k B) = rho r e * J c c' R R := by
    simp only [mem_compl, mem_union, not_or] at hk
    exact J_off hN hr h' he hX (by rw [card_insert_of_notMem hk.2]; omega) hR
      (disjoint_insert_right.mpr ⟨hk.1, dis⟩)
  rw [hc, sum_union ds, sum_congr rfl s1, sum_congr rfl s2, sum_const, sum_const, hX, rest,
    J_off_small hN hr h' he hX hB hR dis, hN] at ins
  have q : ((3*r-1 : ℕ) : ℝ) - B.card - e = 2*r - e := by
    rw [Nat.cast_sub (by omega), ← hB]; push_cast; ring
  rw [q] at ins
  have p : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  simp only [nsmul_eq_mul] at ins
  apply mul_left_cancel₀ p
  unfold del
  field_simp at ins ⊢
  linear_combination ins

/-- Two upper rows sharing all but one slot. -/
theorem J_same (h : Harm d c) (h' : Harm e c') {X Y R : Finset α} (hX : X.card = r)
    (hY : Y.card = r) (hR : R.card = r) (one : (X ∩ Y).card + 1 = r) :
    J c c' X Y = sig r e * J c c' R R := by
  set A := X ∩ Y
  have oc := out_card hN hr one
  have small := J_small hN hr h h' hR one
  have dbl : ∑ k ∈ Aᶜ, ∑ i ∈ Aᶜ, J c c' (insert k A) (insert i A) =
      (2*r-e) * (2*r-d) * J c c' A A := by
    have q (d : ℕ) : ((3*r-1 : ℕ) : ℝ) - A.card - d = 2*r - d := by
      rw [Nat.cast_sub (by omega), ← one]; push_cast; ring
    simp_rw [J_insert h', hN, q, ← mul_sum]
    have := J_insert (c := c') h A A
    simp_rw [J_comm (c := c') (c' := c), hN, q] at this
    rw [this]; ring
  have term (k) (hk : k ∈ Aᶜ) : ∑ i ∈ Aᶜ, J c c' (insert k A) (insert i A) =
      J c c' R R + (2*r-1) * J c c' X Y := by
    have nk := mem_compl.mp hk
    rw [← add_sum_erase _ _ hk]
    congr 1
    · exact J_diag _ _ (by rw [card_insert_of_notMem nk]; omega)
    · rw [sum_congr rfl (g := fun _ => J c c' X Y), sum_const, card_erase_of_mem hk, oc, nsmul_eq_mul,
        Nat.cast_sub (by omega)]
      · push_cast; ring
      · intro i hi
        obtain ⟨ne, hi⟩ := mem_erase.mp hi
        have ni := mem_compl.mp hi
        refine J_eq _ _ ?_ ?_ ?_
        · rw [card_insert_of_notMem nk]; omega
        · rw [card_insert_of_notMem ni]; omega
        · change _ = A.card
          congr 1
          rw [inter_insert_of_notMem, insert_inter_of_notMem nk, inter_self]
          simp [ni, ne]
  rw [sum_congr rfl term, sum_const, oc, nsmul_eq_mul] at dbl
  have p : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have p2 : (2*r-1:ℝ) ≠ 0 := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  unfold sig del
  push_cast at dbl
  field_simp
  linear_combination (1/2) * (dbl + (2*r-e : ℝ) * small)
end

#print axioms J_one
#print axioms J_same
end Erdos1020.Tri
