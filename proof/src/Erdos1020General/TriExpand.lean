import Erdos1020General.TriSquare

/-! Expansion of a function on a layer into its mean and positive degrees, and
the conditional mean of a disjoint second row. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] {r d e : ℕ} {c c' : Finset α → ℝ}

/-- Mean of `g` over the `b`-sets outside `S`. -/
def out (b : ℕ) (g : Finset α → ℝ) (S : Finset α) : ℝ :=
  (∑ B ∈ Sᶜ.powersetCard b, g B) / (Sᶜ.powersetCard b).card

theorem pl_symm (A : Finset α) (π : Equiv.Perm α) : pl (pl A π.symm) π = A := by
  rw [← pl_mul]; ext; simp [Equiv.Perm.mul_def]

theorem out_pl (b : ℕ) (g : Finset α → ℝ) (S : Finset α) (π : Equiv.Perm α) :
    out b g (pl S π) = (∑ B ∈ Sᶜ.powersetCard b, g (pl B π)) / (Sᶜ.powersetCard b).card := by
  unfold out
  rw [card_powersetCard, card_powersetCard, card_compl, card_compl, card_pl]
  congr 1
  symm
  refine sum_nbij' (fun B => pl B π) (fun B => pl B π.symm) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    rw [mem_powersetCard] at hB ⊢
    rw [← pl_compl, card_pl]
    exact ⟨map_subset_map.mpr hB.1, hB.2⟩
  · intro B hB
    rw [mem_powersetCard] at hB ⊢
    refine ⟨fun x hx => ?_, by rw [card_pl, hB.2]⟩
    have m := hB.1 (show π x ∈ B by simpa using hx)
    rw [← pl_compl] at m
    simpa using m
  · intro B _; exact (by simpa using pl_symm B π.symm)
  · intro B _; exact pl_symm B π
  · intro B _; rfl

/-- Conditioning on the first row. -/
theorem E_out (φ g : Finset α → ℝ) {X B : Finset α} (dis : Disjoint X B) :
    E (fun π => φ (pl X π) * g (pl B π)) = E (fun π => φ (pl X π) * out B.card g (pl X π)) := by
  have ne : (Xᶜ.powersetCard B.card).Nonempty :=
    ⟨B, mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_left.mpr dis, rfl⟩⟩
  have p : ((Xᶜ.powersetCard B.card).card : ℝ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
  symm
  rw [E_congr (Y := fun π => ((Xᶜ.powersetCard B.card).card : ℝ)⁻¹ *
      ∑ B' ∈ Xᶜ.powersetCard B.card, φ (pl X π) * g (pl B' π)) fun π => by
    rw [out_pl, ← mul_sum]; ring, E_mul, E_sum,
    sum_congr rfl (g := fun _ => E (fun π => φ (pl X π) * g (pl B π))), sum_const, nsmul_eq_mul,
    inv_mul_cancel_left₀ p]
  intro B' hB
  obtain ⟨s, k⟩ := mem_powersetCard.mp hB
  refine E_pair φ g rfl k ?_
  rw [disjoint_iff_inter_eq_empty.mp dis,
    disjoint_iff_inter_eq_empty.mp (subset_compl_iff_disjoint_left.mp s)]

theorem range_split (f : ℕ → ℝ) (r : ℕ) :
    ∑ d ∈ range (r+1), f d = f 0 + ∑ d ∈ Icc 1 r, f d := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  rfl

section
variable (hN : Fintype.card α = 3*r-1) (hr : 1 ≤ r)
include hN hr

/-- Expansion on the upper layer. -/
theorem expand (f : Finset α → ℝ) : ∃ z : ℕ → Finset α → ℝ, (∀ d, Harm d (z d)) ∧
    ∀ X : Finset α, X.card = r → ∀ π, f (pl X π) =
      E (fun π => f (pl X π)) + ∑ d ∈ Icc 1 r, L X (z d) π := by
  obtain ⟨c, hc, -, e⟩ := decompose r (by omega) f
  refine ⟨c, hc, fun X hX => ?_⟩
  have pt (π : Equiv.Perm α) : f (pl X π) = c 0 ∅ + ∑ d ∈ Icc 1 r, L X (c d) π := by
    rw [e _ (by rw [card_pl, hX]), range_split]
    congr 1
    unfold inc
    refine sum_eq_single_of_mem ∅ (empty_mem_powerset _) fun J _ ne => (hc 0).support J ?_
    simpa using ne
  have m : E (fun π => f (pl X π)) = c 0 ∅ := by
    rw [E_congr pt, E_add, E_const, E_sum, sum_eq_zero, add_zero]
    intro d hd
    rw [mem_Icc] at hd
    exact E_L_upper hN hr (hc d) hd.1 hd.2 hX
  intro π; rw [m]; exact pt π

/-- Expansion on the lower layer, normalised by adding a random slot. -/
theorem expand_low (f : Finset α → ℝ) : ∃ z : ℕ → Finset α → ℝ, (∀ d, Harm d (z d)) ∧
    ∀ A : Finset α, A.card + 1 = r → ∀ π, f (pl A π) =
      E (fun π => f (pl A π)) + ∑ d ∈ Icc 1 r, T A (z d) π := by
  obtain ⟨c, hc, top, e⟩ := decompose (r-1) (by omega) f
  refine ⟨fun d => (1 - d/(2*r) : ℝ)⁻¹ • c d, fun d => (hc d).smul _, fun A hA => ?_⟩
  have pt (π : Equiv.Perm α) : f (pl A π) = c 0 ∅ +
      ∑ d ∈ Icc 1 r, T A ((1 - d/(2*r) : ℝ)⁻¹ • c d) π := by
    have ex : ∑ d ∈ range (r-1+1), inc (c d) (pl A π) = ∑ d ∈ range (r+1), inc (c d) (pl A π) := by
      rw [show r-1+1 = r by omega, sum_range_succ, top r (by omega), inc_zero, add_zero]
    rw [e _ (by rw [card_pl]; omega), ex, range_split]
    congr 1
    · unfold inc
      refine sum_eq_single_of_mem ∅ (empty_mem_powerset _) fun J _ ne => (hc 0).support J ?_
      simpa using ne
    · refine sum_congr rfl fun d hd => ?_
      rw [mem_Icc] at hd
      have p : (1 - d/(2*r) : ℝ) ≠ 0 := by
        have a : (1:ℝ) ≤ r := by exact_mod_cast hr
        have b : (d:ℝ) ≤ r := by exact_mod_cast hd.2
        have : (d:ℝ)/(2*r) < 1 := by rw [div_lt_one (by linarith)]; linarith
        exact (sub_pos.mpr this).ne'
      rw [T_eq hN hr ((hc d).smul _) hA, L_smul, mul_inv_cancel_left₀ p]; rfl
  have m : E (fun π => f (pl A π)) = c 0 ∅ := by
    rw [E_congr pt, E_add, E_const, E_sum, sum_eq_zero, add_zero]
    intro d hd
    rw [mem_Icc] at hd
    exact E_T_zero hN hr ((hc d).smul _) hd.1 hd.2 hA
  intro π; rw [m]; exact pt π
end
#print axioms expand
#print axioms expand_low
#print axioms E_out
end Erdos1020.Tri
