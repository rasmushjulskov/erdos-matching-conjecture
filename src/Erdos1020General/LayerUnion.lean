import EMC.SpectralMixed

/-! Counting on a layer of a disjoint union and its sublayers.
This is the generic part of K5M2Ord, shared by both developments. -/

open Finset
noncomputable section
namespace Erdos1020.K5M2
open EMC EMC.Spec

section Generic
variable {α β : Type*}

theorem avg_map (A : Finset α) (g : α ↪ β) (φ : β → ℝ) :
    avg (A.map g) φ = avg A (fun x => φ (g x)) := by
  simp only [avg, sum_map, card_map]

theorem avg_layer_map (s : Finset α) (e : α ↪ β) (k : ℕ) (φ : Finset β → ℝ) :
    avg (layer k (s.map e)) φ = avg (layer k s) (fun W => φ (W.map e)) := by
  rw [layer, powersetCard_map, avg_map]
  rfl

theorem sum_layer_map (s : Finset α) (e : α ↪ β) (k : ℕ) (φ : Finset β → ℝ) :
    ∑ Z ∈ layer k (s.map e), φ Z = ∑ W ∈ layer k s, φ (W.map e) := by
  rw [layer, powersetCard_map, sum_map]
  rfl

theorem avg_sum_fn {ι : Type*} (A : Finset α) (T : Finset ι) (g : ι → α → ℝ) :
    avg A (fun x => ∑ t ∈ T, g t x) = ∑ t ∈ T, avg A (g t) := by
  rw [avg, sum_comm, sum_div]
  rfl

theorem sum_eq_card_mul_avg (A : Finset α) (f : α → ℝ) :
    ∑ x ∈ A, f x = (A.card : ℝ) * avg A f := by
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  · rw [avg, mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr h).ne')]

variable [DecidableEq α]

/-- Split a layer of a disjoint union `M ∪ T` by the trace on `M`. -/
theorem sum_layer_union {M T : Finset α} (hMT : Disjoint M T) (r : ℕ) (w : Finset α → ℝ) :
    ∑ Z ∈ layer r (M ∪ T), w Z =
      ∑ J ∈ M.powerset, if J.card ≤ r then ∑ W ∈ layer (r - J.card) T, w (J ∪ W) else 0 := by
  rw [← sum_fiberwise_of_maps_to (g := fun Z => Z ∩ M) (t := M.powerset)
    (fun Z _ => mem_powerset.mpr inter_subset_right)]
  refine sum_congr rfl fun J hJ => ?_
  have sub : J ⊆ M := mem_powerset.mp hJ
  split_ifs with hc
  · symm
    refine sum_bij' (fun W _ => J ∪ W) (fun Z _ => Z \ M) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro W hW
      obtain ⟨hWT, hWc⟩ := mem_powersetCard.mp hW
      have hd : Disjoint J W := (hMT.mono_left sub).mono_right hWT
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨union_subset (sub.trans subset_union_left) (hWT.trans subset_union_right), ?_⟩, ?_⟩
      · rw [card_union_of_disjoint hd, hWc]; omega
      · ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxM⟩
          · exact hx
          · exact absurd hxM (disjoint_right.mp hMT (hWT hx))
        · intro hx; exact ⟨Or.inl hx, sub hx⟩
    · intro Z hZ
      obtain ⟨hZ1, hZ2⟩ := mem_filter.mp hZ
      obtain ⟨hZs, hZc⟩ := mem_powersetCard.mp hZ1
      rw [mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨hxZ, hxM⟩ := mem_sdiff.mp hx
        rcases mem_union.mp (hZs hxZ) with h | h
        · exact absurd h hxM
        · exact h
      · have : (Z \ M).card + (Z ∩ M).card = Z.card := card_sdiff_add_card_inter Z M
        rw [hZ2] at this; omega
    · intro W hW
      obtain ⟨hWT, _⟩ := mem_powersetCard.mp hW
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx | hx, hxM⟩
        · exact absurd (sub hx) hxM
        · exact hx
      · intro hx; exact ⟨Or.inr hx, disjoint_right.mp hMT (hWT hx)⟩
    · intro Z hZ
      obtain ⟨_, hZ2⟩ := mem_filter.mp hZ
      rw [← hZ2]
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
  · refine sum_eq_zero fun Z hZ => ?_
    exfalso
    obtain ⟨hZ1, hZ2⟩ := mem_filter.mp hZ
    have h1 := card_le_card (inter_subset_left (s₁ := Z) (s₂ := M))
    rw [hZ2, (mem_powersetCard.mp hZ1).2] at h1
    exact hc h1

/-- Double counting of nested pairs `W ⊆ Z ⊆ S` with `|W| = m`, `|Z| = r`. -/
theorem sum_flags {S : Finset α} {m r : ℕ} (hmr : m ≤ r) (g : Finset α → Finset α → ℝ) :
    ∑ Z ∈ layer r S, ∑ W ∈ layer m Z, g W Z =
      ∑ W ∈ layer m S, ∑ U ∈ layer (r - m) (S \ W), g W (W ∪ U) := by
  rw [sum_comm' (t' := layer m S) (s' := fun W => (layer r S).filter (W ⊆ ·))]
  · refine sum_congr rfl fun W hW => ?_
    obtain ⟨hWS, hWc⟩ := mem_powersetCard.mp hW
    symm
    refine sum_bij' (fun U _ => W ∪ U) (fun Z _ => Z \ W) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro U hU
      obtain ⟨hUS, hUc⟩ := mem_powersetCard.mp hU
      have hd : Disjoint W U :=
        disjoint_left.mpr fun x hx hxU => (mem_sdiff.mp (hUS hxU)).2 hx
      refine mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨union_subset hWS (hUS.trans sdiff_subset), ?_⟩, subset_union_left⟩
      rw [card_union_of_disjoint hd, hWc, hUc]; omega
    · intro Z hZ
      obtain ⟨hZ1, hWZ⟩ := mem_filter.mp hZ
      obtain ⟨hZS, hZc⟩ := mem_powersetCard.mp hZ1
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff hZS le_rfl, ?_⟩
      rw [card_sdiff_of_subset hWZ, hZc, hWc]
    · intro U hU
      obtain ⟨hUS, _⟩ := mem_powersetCard.mp hU
      have hd : Disjoint W U :=
        disjoint_left.mpr fun x hx hxU => (mem_sdiff.mp (hUS hxU)).2 hx
      exact union_sdiff_cancel_left hd
    · intro Z hZ
      exact union_sdiff_of_subset (mem_filter.mp hZ).2
  · intro Z W
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨⟨hZS, hZc⟩, hWZ, hWc⟩
      exact ⟨⟨⟨hZS, hZc⟩, hWZ⟩, hWZ.trans hZS, hWc⟩
    · rintro ⟨⟨⟨hZS, hZc⟩, hWZ⟩, _, hWc⟩
      exact ⟨⟨hZS, hZc⟩, hWZ, hWc⟩

/-- Uniform faces of a uniform set are uniform. -/
theorem avg_faces {S : Finset α} {m r : ℕ} (hmr : m ≤ r) (hrS : r ≤ S.card)
    (φ : Finset α → ℝ) :
    avg (layer r S) (fun Z => avg (layer m Z) φ) = avg (layer m S) φ := by
  have hZ : ∀ Z ∈ layer r S, avg (layer m Z) φ = (∑ W ∈ layer m Z, φ W) / (r.choose m : ℝ) := by
    intro Z hZ; rw [avg, card_powersetCard, (mem_powersetCard.mp hZ).2]
  rw [avg_congr hZ]
  unfold avg
  rw [← sum_div, sum_flags hmr (fun W _ => φ W)]
  have hc : ∀ W ∈ layer m S, ∑ _U ∈ layer (r - m) (S \ W), φ W =
      ((S.card - m).choose (r - m) : ℝ) * φ W := by
    intro W hW
    rw [sum_const, card_powersetCard, card_sdiff_of_subset (mem_powersetCard.mp hW).1,
      (mem_powersetCard.mp hW).2, nsmul_eq_mul]
  rw [sum_congr rfl hc, ← mul_sum, card_powersetCard, card_powersetCard]
  have key : (S.card.choose r : ℝ) * (r.choose m : ℝ) =
      (S.card.choose m : ℝ) * ((S.card - m).choose (r - m) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := S.card) hmr
  have h1 : (0:ℝ) < (S.card.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrS
  have h2 : (0:ℝ) < (r.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmr
  have h3 : (0:ℝ) < ((S.card - m).choose (r - m) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h4 : (0:ℝ) < (S.card.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_div, div_eq_div_iff (by positivity) h4.ne', mul_comm (r.choose m : ℝ), key]
  ring

end Generic

#print axioms avg_layer_map
#print axioms sum_layer_union
#print axioms sum_flags
#print axioms avg_faces
end Erdos1020.K5M2
