import Erdos1020General.TriPlacement

/-! Inner products of harmonic functions at two groups of `r` slots,
for `3*r-1` slots. Only four intersection sizes occur. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] {r d e : ℕ} {c c' : Finset α → ℝ}

/-- Sum of an array over all sets containing `K`. -/
def above (c : Finset α → ℝ) (K : Finset α) : ℝ := ∑ J, if K ⊆ J then c J else 0

theorem Harm.above_top (h : Harm d c) {K : Finset α} (hK : K.card = d) : above c K = c K := by
  unfold above
  rw [sum_eq_single K]
  · simp
  · intro J _ ne
    split_ifs with s
    · refine h.support J fun e => ne (eq_of_subset_of_card_le s (by omega)).symm
    · rfl
  · simp

theorem above_sum (h : Harm d c) (K : Finset α) :
    ∑ i ∈ Kᶜ, above c (insert i K) = ((d : ℝ) - K.card) * above c K := by
  unfold above
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun J _ => ?_
  by_cases s : K ⊆ J
  · rw [ite_eq_left s]
    have : ∑ i ∈ Kᶜ, (if insert i K ⊆ J then c J else 0) = ∑ i ∈ J \ K, c J := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext i; simp [insert_subset_iff, s, and_comm]
    rw [this, sum_const, nsmul_eq_mul, card_sdiff_of_subset s, Nat.cast_sub (card_le_card s)]
    by_cases hJ : J.card = d
    · rw [hJ]
    · rw [h.support J hJ]; ring
  · rw [ite_eq_right s, mul_zero]
    exact sum_eq_zero fun i _ => ite_eq_right fun m => s ((subset_insert _ _).trans m)

theorem Harm.above_low (h : Harm d c) : ∀ m (K : Finset α), K.card + m + 1 = d → above c K = 0
  | 0, K, hK => by
    have e := above_sum h K
    have t : ∑ i ∈ Kᶜ, above c (insert i K) = Tri.down c K := by
      unfold Tri.down
      refine sum_congr rfl fun i hi => h.above_top ?_
      rw [card_insert_of_notMem (mem_compl.mp hi)]; omega
    rw [t, h.down, ← hK] at e
    push_cast at e; linarith
  | m+1, K, hK => by
    have e := above_sum h K
    rw [sum_eq_zero fun i hi => h.above_low m (insert i K) (by
      rw [card_insert_of_notMem (mem_compl.mp hi)]; omega), ← hK] at e
    push_cast at e
    have p : (0:ℝ) < m + 2 := by positivity
    have z : ((m:ℝ) + 2) * above c K = 0 := by linarith
    exact (mul_eq_zero.mp z).resolve_left p.ne'

/-- Complementation acts by a sign. -/
theorem Harm.compl (h : Harm d c) (X : Finset α) : inc c Xᶜ = (-1)^d * inc c X := by
  have point (J : Finset α) : (if J ⊆ Xᶜ then c J else 0) =
      ∑ K ∈ X.powerset, (-1:ℝ)^K.card * if K ⊆ J then c J else 0 := by
    have s := sum_powerset_neg_one_pow_card (x := X ∩ J)
    have s' : ∑ K ∈ (X ∩ J).powerset, (-1:ℝ)^K.card = if X ∩ J = ∅ then 1 else 0 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) s
    have f : (X ∩ J).powerset = X.powerset.filter (· ⊆ J) := by
      ext K; simp [subset_inter_iff]
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, ← f, ← sum_mul, s']
    have q : J ⊆ Xᶜ ↔ X ∩ J = ∅ := by
      rw [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty, inter_comm]
    simp only [q]
    split_ifs <;> simp
  have l : inc c Xᶜ = ∑ J, if J ⊆ Xᶜ then c J else 0 := by
    unfold inc
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext J; simp
  rw [l, sum_congr rfl fun J _ => point J, sum_comm, inc, mul_sum]
  refine sum_congr rfl fun K _ => ?_
  rw [← mul_sum]
  change _ * above c K = _
  rcases lt_trichotomy K.card d with lt | eq | gt
  · rw [h.above_low (d - K.card - 1) K (by omega), h.support K lt.ne]; simp
  · rw [h.above_top eq, eq]
  · have z : above c K = 0 := by
      refine sum_eq_zero fun J _ => ?_
      split_ifs with s
      · exact h.support J (by have := card_le_card s; omega)
      · rfl
    rw [z, h.support K gt.ne']; simp

/-- The harmonic function with array `c` at the labels in `X`. -/
def L (X : Finset α) (c : Finset α → ℝ) (π : Equiv.Perm α) : ℝ := inc c (pl X π)

theorem L_insert (h : Harm d c) (X : Finset α) (π : Equiv.Perm α) :
    ∑ i ∈ Xᶜ, L (insert i X) c π = ((Fintype.card α : ℝ) - X.card - d) * L X c π := by
  have := h.sum_insert (pl X π)
  rw [← pl_compl, sum_pl, card_pl] at this
  simpa only [L, pl_insert] using this

theorem L_erase (h : Harm d c) (X : Finset α) (π : Equiv.Perm α) :
    ∑ i ∈ X, L (X.erase i) c π = ((X.card : ℝ) - d) * L X c π := by
  have := h.sum_erase (pl X π)
  rw [sum_pl, card_pl] at this
  simpa only [L, pl_erase] using this

/-- Inner product at two slot sets. -/
def J (c c' : Finset α → ℝ) (X Y : Finset α) : ℝ := E fun π => L X c π * L Y c' π

theorem J_comm (X Y : Finset α) : J c c' X Y = J c' c Y X := E_congr fun _ => mul_comm _ _

theorem J_eq (c c' : Finset α → ℝ) {X Y X' Y' : Finset α} (a : X.card = X'.card)
    (b : Y.card = Y'.card) (i : (X ∩ Y).card = (X' ∩ Y').card) : J c c' X Y = J c c' X' Y' :=
  E_pair (inc c) (inc c') a b i

theorem J_insert (h : Harm e c') (X Y : Finset α) :
    ∑ i ∈ Yᶜ, J c c' X (insert i Y) = ((Fintype.card α : ℝ) - Y.card - e) * J c c' X Y := by
  unfold J
  rw [← E_sum, ← E_mul]
  refine E_congr fun π => ?_
  rw [← mul_sum, L_insert h]; ring

theorem J_erase (h : Harm e c') (X Y : Finset α) :
    ∑ i ∈ Y, J c c' X (Y.erase i) = ((Y.card : ℝ) - e) * J c c' X Y := by
  unfold J
  rw [← E_sum, ← E_mul]
  refine E_congr fun π => ?_
  rw [← mul_sum, L_erase h]; ring

theorem J_disjoint (h : Harm e c') (X : Finset α) : ∀ m (Y : Finset α), Disjoint X Y →
    X.card + Y.card + m = Fintype.card α →
    ((Fintype.card α - X.card).choose e : ℝ) * J c c' X Y =
      (Y.card).choose e * ((-1)^e * J c c' X X)
  | 0, Y, hd, hc => by
    have : Y = Xᶜ := eq_of_subset_of_card_le (subset_compl_iff_disjoint_left.mpr hd)
      (by rw [card_compl]; omega)
    subst this
    rw [card_compl]
    congr 1
    unfold J
    rw [← E_mul]
    refine E_congr fun π => ?_
    simp only [L, pl_compl, h.compl]; ring
  | m+1, Y, hd, hc => by
    obtain ⟨i, hi⟩ : (X ∪ Y)ᶜ.Nonempty := by
      rw [← card_pos, card_compl, card_union_of_disjoint hd]; omega
    simp only [mem_compl, mem_union, not_or] at hi
    have hd' : Disjoint X (insert i Y) := disjoint_insert_right.mpr ⟨hi.1, hd⟩
    have ih := J_disjoint h X m (insert i Y) hd' (by rw [card_insert_of_notMem hi.2]; omega)
    have er := J_erase (c := c) h X (insert i Y)
    have same (k) (hk : k ∈ insert i Y) : J c c' X ((insert i Y).erase k) = J c c' X Y := by
      apply J_eq _ _ rfl
      · rw [card_erase_of_mem hk, card_insert_of_notMem hi.2]; rfl
      · rw [disjoint_iff_inter_eq_empty.mp hd,
          disjoint_iff_inter_eq_empty.mp (hd'.mono_right (erase_subset _ _))]
    rw [sum_congr rfl same, sum_const, nsmul_eq_mul, card_insert_of_notMem hi.2] at er
    rw [card_insert_of_notMem hi.2] at ih
    have ch : ((Y.card).choose e : ℝ) * (Y.card + 1) =
        ((Y.card + 1).choose e) * ((Y.card : ℝ) + 1 - e) := by
      have := Nat.choose_mul_succ_eq Y.card e
      by_cases le : e ≤ Y.card + 1
      · rw [show (Y.card : ℝ) + 1 - e = ((Y.card + 1 - e : ℕ) : ℝ) by push_cast [le]; ring]
        exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
    have p : ((Y.card : ℝ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ p
    push_cast at er
    linear_combination ((Fintype.card α - X.card).choose e : ℝ) * er +
      ((Y.card : ℝ) + 1 - e) * ih - ((-1)^e * J c c' X X) * ch

#print axioms J_disjoint
end Erdos1020.Tri
