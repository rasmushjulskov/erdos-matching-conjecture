import Erdos1020General.TriBounds

/-! Means of products: two expanded functions, and a pair indicator against a
single row. Slot symmetry moves every single row onto a direction. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] {r d e : ℕ}

/-- `F` is its mean plus the arrays `z d` seen along the direction `D`. -/
def Exp (r : ℕ) (D : Dir α) (z : ℕ → Finset α → ℝ) (F : Equiv.Perm α → ℝ) : Prop :=
  ∀ π, F π = E F + ∑ d ∈ Icc 1 r, D d (z d) π

def Inv (S : Finset α) (q : Equiv.Perm α → ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ π, q (π * Equiv.swap i j) = q π

theorem inv_row {S X : Finset α} (f : Finset α → ℝ) (h : S ⊆ X ∨ Disjoint S X) :
    Inv S fun π => f (pl X π) := by
  intro i hi j hj π
  beta_reduce
  rw [pl_mul, pl_swap]
  rcases h with h | h
  · simp [h hi, h hj]
  · simp [disjoint_left.mp h hi, disjoint_left.mp h hj]

theorem Inv.mul {S : Finset α} {q q' : Equiv.Perm α → ℝ} (h : Inv S q) (h' : Inv S q') :
    Inv S fun π => q π * q' π := fun i hi j hj π => by
  beta_reduce; rw [h i hi j hj, h' i hi j hj]

theorem moved {q : Equiv.Perm α → ℝ} {σ : Equiv.Perm α} (h : ∀ π, q (π * σ) = q π)
    (S : Finset α) (c : Finset α → ℝ) :
    E (fun π => q π * L S c π) = E (fun π => q π * L (pl S σ) c π) := by
  rw [← E_slots σ]
  exact E_congr fun π => by rw [h, L, L, pl_mul]

theorem swap_insert {S B : Finset α} {i j : α} (hi : i ∉ B) (hj : j ∉ B) :
    pl (insert i B) (Equiv.swap i j) = insert j B := by
  rw [pl_insert, Equiv.swap_apply_left, pl_swap]; simp [hi, hj]

theorem swap_erase {X : Finset α} {i j : α} (hi : i ∈ X) (hj : j ∈ X) :
    pl (X.erase i) (Equiv.swap i j) = X.erase j := by
  rw [pl_erase, Equiv.swap_apply_left, pl_swap]; simp [hi, hj]

/-- A random slot of `Z` can replace a fixed one. -/
theorem to_P {q : Equiv.Perm α → ℝ} {B Z : Finset α} (h : Inv Z q) (dis : Disjoint B Z) {i : α}
    (hi : i ∈ Z) (c : Finset α → ℝ) :
    E (fun π => q π * L (insert i B) c π) = E (fun π => q π * P B Z c π) := by
  symm
  refine E_mean_right ⟨i, hi⟩ q (fun j => L (insert j B) c) _ fun j hj => ?_
  rw [moved (h i hi j hj) (insert i B),
    swap_insert (S := Z) (disjoint_right.mp dis hi) (disjoint_right.mp dis hj)]

theorem to_U {q : Equiv.Perm α → ℝ} {W : Finset α} (h : Inv W q) {i : α}
    (hi : i ∈ W) (c : Finset α → ℝ) :
    E (fun π => q π * L (W.erase i) c π) = E (fun π => q π * U W c π) := by
  symm
  refine E_mean_right ⟨i, hi⟩ q (fun j => L (W.erase j) c) _ fun j hj => ?_
  rw [moved (h i hi j hj) (W.erase i), swap_erase hi hj]

section
variable (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r) {R : Finset α} (hR : R.card = r)
include hN hr

/-- A lower row inside `X`. -/
theorem to_L {q : Equiv.Perm α → ℝ} {X : Finset α} (hX : X.card = r) (h : Inv X q) {i : α}
    (hi : i ∈ X) {c : Finset α → ℝ} (hc : Harm d c) :
    E (fun π => q π * T (X.erase i) c π) = del r d * E (fun π => q π * L X c π) := by
  have p : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have u : E (fun π => q π * U X c π) = (1 - d/r) * E (fun π => q π * L X c π) := by
    rw [← E_mul]
    refine E_congr fun π => ?_
    unfold U
    rw [L_erase hc, hX]; field_simp
  rw [E_T hN hr hc (by rw [card_erase_of_mem hi]; omega), to_U h hi, u]
  unfold del; ring

/-- A lower row inside `W`. -/
theorem to_W {q : Equiv.Perm α → ℝ} {W : Finset α} (hW : W.card = r+1) (h : Inv W q) {i j : α}
    (hi : i ∈ W) (hj : j ∈ W) (ne : i ≠ j) {c : Finset α → ℝ} (hc : Harm d c) :
    E (fun π => q π * T ((W.erase i).erase j) c π) = del r d * E (fun π => q π * U W c π) := by
  have sub : W.erase i ⊆ W := erase_subset _ _
  rw [to_L hN hr (by rw [card_erase_of_mem hi, hW]; omega)
    (fun a ha b hb => h a (sub ha) b (sub hb)) (mem_erase.mpr ⟨ne.symm, hj⟩) hc, to_U h hi]

/-- The third row with a slot taken from either member of a symmetric pair. -/
theorem to_T {f : Finset α → ℝ} {X Y C : Finset α} (hX : X.card = r) (hY : Y.card = r)
    (xy : Disjoint X Y) (eC : Cᶜ = X ∪ Y) {i : α} (hi : i ∈ X) (c : Finset α → ℝ) :
    E (fun π => f (pl X π) * f (pl Y π) * L (insert i C) c π) =
      E (fun π => f (pl X π) * f (pl Y π) * T C c π) := by
  have nC {k : α} (hk : k ∈ X ∪ Y) : k ∉ C := by rw [← eC] at hk; exact mem_compl.mp hk
  have iX : Inv X fun π => f (pl X π) * f (pl Y π) := (inv_row f (.inl Subset.rfl)).mul (inv_row f (.inr xy))
  have iY : Inv Y fun π => f (pl X π) * f (pl Y π) :=
    (inv_row f (.inr xy.symm)).mul (inv_row f (.inl Subset.rfl))
  symm
  refine E_mean_right (S := Cᶜ) ⟨i, by rw [eC]; exact mem_union_left _ hi⟩ _
    (fun j => L (insert j C) c) _ fun j hj => ?_
  rw [eC] at hj
  rcases mem_union.mp hj with h | h
  · rw [moved (iX i hi j h) (insert i C),
      swap_insert (S := X) (nC (mem_union_left _ hi)) (nC hj)]
  · obtain ⟨σ, s1, s2⟩ := align_pair (A := X) (B := Y) (A' := Y) (B' := X) (by omega) (by omega)
      (by rw [inter_comm])
    have sC : pl C σ = C := by
      rw [← compl_compl C, eC, pl_compl]; congr 1
      unfold pl at *
      rw [map_union, s1, s2, union_comm]
    have mi : σ i ∈ Y := by rw [← s1]; exact apply_mem_pl.mpr hi
    rw [moved (σ := σ) (fun π => by simp only [pl_mul, s1, s2, mul_comm]) (insert i C), pl_insert, sC,
      moved (iY _ mi j h) (insert (σ i) C),
      swap_insert (S := Y) (nC (mem_union_right _ mi)) (nC hj)]

include hR

theorem Exp.coef {D D' : Dir α} {κ : ℕ → ℝ} {z : ℕ → Finset α → ℝ} {F : Equiv.Perm α → ℝ}
    (x : Exp r D z F) (hz : ∀ d, Harm d (z d)) (g : Gr r R D D' κ) (m : Mean0 r D') (h0 : 1 ≤ d) (hd : d ≤ r)
    {a : Finset α → ℝ} (ha : Harm d a) :
    E (fun π => F π * D' d a π) = κ d * J (z d) a R R := by
  rw [E_congr (Y := fun π => E F * D' d a π + ∑ e ∈ Icc 1 r, D e (z e) π * D' d a π) fun π => by
    rw [← sum_mul, ← add_mul, ← x], E_add, E_mul, m d a ha h0 hd, mul_zero, zero_add, E_sum,
    sum_eq_single_of_mem d (mem_Icc.mpr ⟨h0, hd⟩)]
  · exact g d d _ _ (hz d) ha h0 hd h0 hd
  · intro e he ne
    rw [mem_Icc] at he
    rw [g e d _ _ (hz e) ha he.1 he.2 h0 hd, J_zero hN hr (hz e) ha he.2 hd ne hR, mul_zero]

theorem Exp.mul {D D' : Dir α} {κ : ℕ → ℝ} {z y : ℕ → Finset α → ℝ} {F F' : Equiv.Perm α → ℝ}
    (x : Exp r D z F) (x' : Exp r D' y F') (hz : ∀ d, Harm d (z d)) (hy : ∀ d, Harm d (y d))
    (g : Gr r R D D' κ) (m : Mean0 r D') :
    E (fun π => F π * F' π) = E F * E F' + ∑ d ∈ Icc 1 r, κ d * J (z d) (y d) R R := by
  rw [E_congr (Y := fun π => E F' * F π + ∑ d ∈ Icc 1 r, F π * D' d (y d) π) fun π => by
    rw [← mul_sum, mul_comm (E F'), ← mul_add, ← x'], E_add, E_mul, E_sum, mul_comm]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [mem_Icc] at hd
  exact Exp.coef hN hr hR x hz g m hd.1 hd.2 (hy d)
omit hN hr hR in
/-- A test against any function. -/
theorem Exp.test {D : Dir α} {z : ℕ → Finset α → ℝ} {F : Equiv.Perm α → ℝ} (x : Exp r D z F)
    (q : Equiv.Perm α → ℝ) :
    E (fun π => q π * F π) = E q * E F + ∑ d ∈ Icc 1 r, E (fun π => q π * D d (z d) π) := by
  rw [E_congr (Y := fun π => E F * q π + ∑ d ∈ Icc 1 r, q π * D d (z d) π) fun π => by
    rw [← mul_sum, mul_comm (E F), ← mul_add, ← x], E_add, E_mul, E_sum, mul_comm]
end
#print axioms to_T
#print axioms Exp.mul
end Erdos1020.Tri
