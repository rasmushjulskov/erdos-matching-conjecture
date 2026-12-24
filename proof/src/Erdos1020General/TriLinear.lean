import Erdos1020General.TriSwaps

/-! The degree-one part of a shifted function decreases along the labels. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] [LT α] {r : ℕ}

/-- The difference of two labels. -/
def dif (x y : α) (J : Finset α) : ℝ := (if J = {x} then 1 else 0) - if J = {y} then 1 else 0

theorem harm_dif (x y : α) : Harm 1 (dif x y) := by
  refine ⟨fun J hJ => ?_, fun K => ?_⟩
  · unfold dif
    rw [ite_eq_right (by rintro rfl; simp at hJ), ite_eq_right (by rintro rfl; simp at hJ), sub_zero]
  · unfold Tri.down dif
    rw [sum_sub_distrib, sub_eq_zero]
    have one (x : α) : ∑ i ∈ Kᶜ, (if insert i K = {x} then (1:ℝ) else 0) = if K = ∅ then 1 else 0 := by
      split_ifs with e
      · subst e; simp
      · refine sum_eq_zero fun i hi => ite_eq_right fun h => ?_
        obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.mpr e
        have a : i = x := by simpa [h] using mem_insert_self i K
        have b : k = x := by simpa [h] using mem_insert_of_mem (b := i) hk
        exact mem_compl.mp hi (a.trans b.symm ▸ hk)
    rw [one, one]

theorem inc_dif (x y : α) (S : Finset α) :
    inc (dif x y) S = (if x ∈ S then 1 else 0) - if y ∈ S then 1 else 0 := by
  rw [(harm_dif x y).inc_one, ← sum_ite_eq' S x fun _ => (1:ℝ), ← sum_ite_eq' S y fun _ => (1:ℝ),
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp [dif]

theorem E_labels (τ : Equiv.Perm α) (X : Equiv.Perm α → ℝ) : E (fun π => X (τ * π)) = E X := by
  unfold E
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) X

def ev (x y : α) (S : Finset α) : Prop := x ∈ S ∧ y ∉ S
instance (x y : α) (S : Finset α) : Decidable (ev x y S) := inferInstanceAs (Decidable (_ ∧ _))

theorem E_dif (f : Finset α → ℝ) (x y : α) (S : Finset α) :
    E (fun π => f (pl S π) * L S (dif x y) π) =
      E fun π => if ev x y (pl S π) then f (pl S π) - f (pl (pl S π) (Equiv.swap x y)) else 0 := by
  have a : E (fun π => if ev y x (pl S π) then f (pl S π) else 0) =
      E fun π => if ev x y (pl S π) then f (pl (pl S π) (Equiv.swap x y)) else 0 := by
    rw [← E_labels (Equiv.swap x y)]
    refine E_congr fun π => ?_
    rw [pl_mul]
    congr 1
    simp only [ev, mem_pl (A := pl S π), Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_left]
  rw [E_congr (Y := fun π => (if ev x y (pl S π) then f (pl S π) else 0) -
    if ev y x (pl S π) then f (pl S π) else 0) fun π => ?_, E_sub, a, ← E_sub]
  · exact E_congr fun π => by split_ifs <;> simp
  · unfold L ev
    rw [inc_dif]
    by_cases p : x ∈ pl S π <;> by_cases q : y ∈ pl S π <;> simp [p, q]

theorem ev_pos {x y : α} (ne : x ≠ y) {S : Finset α} (a : S.Nonempty) (b : Sᶜ.Nonempty) :
    0 < E fun π => if ev x y (pl S π) then (1:ℝ) else 0 := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  have hj := mem_compl.mp hj
  have ij : i ≠ j := fun e => hj (e ▸ hi)
  -- a placement sending i to x and j to y
  let π : Equiv.Perm α := Equiv.swap i x * Equiv.swap j (Equiv.swap i x y)
  have k : Equiv.swap i x y ≠ i := by
    intro e
    exact ne ((Equiv.swap i x).injective (e.trans (Equiv.swap_apply_right i x).symm)).symm
  have p1 : π i = x := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne ij k.symm, Equiv.swap_apply_left]
  have p2 : π j = y := by
    simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  have h : ev x y (pl S π) := by
    rw [← p1, ← p2]; exact ⟨apply_mem_pl.mpr hi, fun m => hj (apply_mem_pl.mp m)⟩
  unfold E
  refine div_pos (sum_pos' (fun σ _ => by positivity) ⟨π, mem_univ _, ?_⟩) (by
    exact_mod_cast Fintype.card_pos)
  rw [ite_eq_left h]; norm_num

theorem linear_shifted (hN : Fintype.card α = 3*r-1) (hr : 2 ≤ r) {h : Finset α → ℝ}
    (hs : Sh (r-1) h) {z : ℕ → Finset α → ℝ} (hz : ∀ d, Harm d (z d)) {A : Finset α}
    (hA : A.card + 1 = r) (eh : Exp r (fun _ => T A) z fun π => h (pl A π))
    (irr : ∀ x y : α, x < y → x ≠ y) (x y : α) (lt : x < y) : z 1 {y} ≤ z 1 {x} := by
  have ne := irr x y lt
  obtain ⟨i, hi⟩ : Aᶜ.Nonempty := by rw [← card_pos, card_compl]; omega
  have hi := mem_compl.mp hi
  set R := insert i A
  have hR : R.card = r := by rw [card_insert_of_notMem hi, hA]
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have dp : 0 < del r 1 := by
    have : del r 1 = (r-1)*(2*r-1)/(2*r^2) := by unfold del; push_cast; field_simp
    rw [this]
    have : (0:ℝ) < r - 1 := by linarith
    have : (0:ℝ) < 2*r - 1 := by linarith
    positivity
  have sp : (0:ℝ) < 1 - (1:ℕ)/(2*r) := by
    rw [sub_pos, div_lt_one (by linarith)]; push_cast; linarith
  have c := eh.coef hN (by omega) hR hz (gTT hN (by omega) hR hA) (mT hN (by omega) hR hA) le_rfl
    (by omega) (harm_dif x y)
  rw [E_T hN (by omega) (harm_dif x y) hA, E_dif] at c
  have nn : 0 ≤ E fun π => if ev x y (pl A π) then
      h (pl A π) - h (pl (pl A π) (Equiv.swap x y)) else 0 := E_nonneg fun π => by
    split_ifs with e
    · set S := pl A π
      have y' : y ∈ pl S (Equiv.swap x y) := by simpa using e.1
      have x' : x ∉ pl S (Equiv.swap x y) := by simpa using e.2
      have := hs x y lt (pl S (Equiv.swap x y)) (by simp only [card_pl, S]; omega) y' x'
      rw [← swap_set y' x'] at this
      have back := pl_symm S (Equiv.swap x y)
      rw [Equiv.symm_swap] at back
      rw [back] at this
      linarith
    · exact le_rfl
  have jp : 0 ≤ J (z 1) (dif x y) R R :=
    nonneg_of_mul_nonneg_right (c ▸ mul_nonneg sp.le nn) dp
  unfold J at jp
  rw [show E (fun π => L R (z 1) π * L R (dif x y) π) = _ from E_dif (inc (z 1)) x y R,
    E_congr (Y := fun π => (z 1 {x} - z 1 {y}) * if ev x y (pl R π) then (1:ℝ) else 0) fun π => ?_,
    E_mul] at jp
  · have := nonneg_of_mul_nonneg_left jp (ev_pos ne (S := R) (by rw [← card_pos]; omega)
      (by rw [← card_pos, card_compl]; omega))
    linarith
  · split_ifs with e
    · rw [Equiv.swap_comm, swap_set e.1 e.2, (hz 1).inc_one, (hz 1).inc_one,
        sum_insert (by simp [e.2]), ← add_sum_erase _ _ e.1]
      ring
    · ring
#print axioms linear_shifted
end Erdos1020.Tri
