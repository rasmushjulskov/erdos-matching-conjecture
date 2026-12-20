import Erdos1020General.TwinEndBridge
import Erdos1020General.K3Chord

/-!
# Hall / Bipartite Double-Cover and EKR-Forced Duality for LS(3, r)

Three unconditional, all-rank (pure-kernel, no-shifting-required) structural results
for the cover-cost / LP-duality formulation of `LS(3, r)` on `Q = [3r - 1]`:

1. `bipartite_matching_cover_bound`: Any valid matching `M` in the bipartite double
   cover of the forbidden-pair graph `G_H` unconditionally lower-bounds twice the
   missing count `|layer (3r-1) r \ G|`. This formally validates every matching-pruned
   leaf of the fractional `LS(3, r)` branch-and-bound certificates (`r = 3, 4, 5`).
2. `ekr_of_twinEndBridge` & `ekr_subset`: Pure 2-matching `LS(2, r)` plus
   `twinEndBridge` yields exact Erdős–Ko–Rado (`|F| ≤ (n - 1).choose (m - 1)` for
   `2m ≤ n`) with zero external dependencies.
3. `ekr_forced_dual_bound` & `intersecting_ekr_sharpened`: Partitioning `layer q r`
   into upper shadow `S = ∂⁺H`, forced vertices `F = N_{G_H}(S)`, and remainder `R`,
   every vertex in `F` is missing and every vertex in `R` has intersecting link
   `H|_{Q \ B}` of size at most `(2r - 2).choose (r - 2)` by EKR, giving the explicit
   all-`r` fractional dual lower bound
     `2 * (2r - 2).choose (r - 2) * |F| + |remEdges| ≤ 2 * (2r - 2).choose (r - 2) * |missing|`.
   For intersecting `H`, this sharpens `K3Chord.guard_incidence` from `2|H| ≤ |missing|`
   to `(2r - 1)|H| ≤ (r - 1)|missing|`.
-/

namespace Erdos1020.LS3Hall
open Finset Twin

/-! ## 1. Bipartite double-cover matching lower bound (all r ≥ 1) -/

/-- A matching in the bipartite double cover of the Kneser-colored graph `G_H`:
each ordered pair `(B, C) ∈ M` consists of disjoint `r`-sets whose complement
lies in `H`, with distinct left endpoints and distinct right endpoints. -/
def IsDoubleCoverMatching {q : ℕ} (r : ℕ) (H : Family q)
    (M : Finset (Finset (Fin q) × Finset (Fin q))) : Prop :=
  (∀ e ∈ M, e.1.card = r ∧ e.2.card = r ∧ Disjoint e.1 e.2 ∧ (e.1 ∪ e.2)ᶜ ∈ H) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- Every matching in the bipartite double cover of `G_H` satisfies
`|M| ≤ 2 * |layer q r \ G|`. No shifting or insertion assumption is required. -/
theorem bipartite_matching_cover_bound {q r : ℕ} (hr : 1 ≤ r)
    {G H : Family q}
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    {M : Finset (Finset (Fin q) × Finset (Fin q))}
    (hM : IsDoubleCoverMatching r H M) :
    M.card ≤ 2 * (layer q r \ G).card := by
  classical
  obtain ⟨hEdge, hInjL, hInjR⟩ := hM
  let D := layer q r \ G
  let ML := M.filter fun e => e.1 ∉ G
  let MR := M.filter fun e => e.2 ∉ G
  have hCover : M ⊆ ML ∪ MR := by
    intro e he
    by_cases h1 : e.1 ∉ G
    · exact mem_union_left _ (mem_filter.mpr ⟨he, h1⟩)
    · push Not at h1
      by_cases h2 : e.2 ∉ G
      · exact mem_union_right _ (mem_filter.mpr ⟨he, h2⟩)
      · push Not at h2
        obtain ⟨c1, _, disj, memH⟩ := hEdge e he
        have ne12 : e.1 ≠ e.2 := disj.ne (card_pos.mp (c1.symm ▸ hr : 0 < e.1.card)).ne_empty
        have d1 : Disjoint e.1 (e.1 ∪ e.2)ᶜ :=
          disjoint_compl_right.mono_right (compl_le_compl subset_union_left)
        have d2 : Disjoint e.2 (e.1 ∪ e.2)ᶜ :=
          disjoint_compl_right.mono_right (compl_le_compl subset_union_right)
        exact (guard _ memH (outside_pair h1 h2 ne12 disj d1 d2)).elim
  have hL : ML.card ≤ D.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro e he
      obtain ⟨hm, notG⟩ := mem_filter.mp he
      exact mem_sdiff.mpr ⟨in_layer.mpr (hEdge e hm).1, notG⟩
    · intro e₁ h1 e₂ h2 eq
      exact hInjL e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1 eq
  have hR : MR.card ≤ D.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro e he
      obtain ⟨hm, notG⟩ := mem_filter.mp he
      exact mem_sdiff.mpr ⟨in_layer.mpr (hEdge e hm).2.1, notG⟩
    · intro e₁ h1 e₂ h2 eq
      exact hInjR e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1 eq
  have hSub := (card_le_card hCover).trans (card_union_le ML MR)
  change M.card ≤ 2 * D.card
  omega

/-! ## 2. Exact Erdős–Ko–Rado via `LS(2, r)` + `twinEndBridge` -/

private lemma choose_two_eq (r : ℕ) (hr : 1 ≤ r) :
    (2 * r - 2).choose r = Twin.star (2 * r - 1) 1 (r - 1) := by
  cases r with
  | zero => omega
  | succ d =>
    cases d with
    | zero => decide
    | succ e =>
      have h1 : Twin.star (2 * (e + 2) - 1) 1 (e + 2 - 1) = (2 * (e + 2) - 2).choose e := by
        unfold Twin.star
        have eq1 : 2 * (e + 2) - 1 = (2 * e + 2) + 1 := by omega
        have eq2 : 2 * (e + 2) - 2 = 2 * e + 2 := by omega
        rw [eq1, show 2 * e + 2 + 1 - 1 = 2 * e + 2 by omega,
          show e + 2 - 1 = e + 1 by omega, Nat.choose_succ_succ', eq2]
        omega
      rw [h1]
      have hs := Nat.choose_symm (show e + 2 ≤ 2 * (e + 2) - 2 by omega)
      have eq : 2 * (e + 2) - 2 - (e + 2) = e := by omega
      rw [eq] at hs
      exact hs.symm

/-- `LS(2, r)` is immediate: every `Y ∈ H` forbids its unique complement `Yᶜ` from `G`. -/
theorem ls_two (r : ℕ) (hr : 1 ≤ r) : LSStatement 2 r := by
  cases r with
  | zero => omega
  | succ d =>
    apply (ls_iff_pairs 2 (d + 1)).mpr
    intro q s G H _ ug uh _ guard
    have hq : q = 2 * (d + 1) - 1 := rfl
    have hs : s = 1 := rfl
    have map_card : H.card ≤ (layer q (d + 1) \ G).card := by
      apply card_le_card_of_injOn (fun Y => Yᶜ)
      · intro Y hY
        have cy : Yᶜ.card = d + 1 := by
          rw [card_compl, Fintype.card_fin, uh Y hY, hq]; omega
        refine mem_sdiff.mpr ⟨in_layer.mpr cy, fun hmem => ?_⟩
        apply guard Y hY
        refine ⟨{Yᶜ}, ?_, by simp [hs], by simp⟩
        rw [singleton_subset_iff]
        exact mem_filter.mpr ⟨hmem, disjoint_compl_left⟩
      · intro Y₁ _ Y₂ _ eq
        exact compl_injective eq
    have split : (layer q (d + 1) \ G).card + G.card = q.choose (d + 1) := by
      rw [← layer_size, card_sdiff_add_card_eq_card (fun X hX => in_layer.mpr (ug X hX))]
    have hcoef : (q - s).choose (d + 1) = Twin.star q s d := by
      have eq1 : q - s = 2 * (d + 1) - 2 := by omega
      rw [eq1]
      simpa [hq, hs] using choose_two_eq (d + 1) (by omega)
    rw [hcoef]
    have hle : G.card + H.card ≤ q.choose (d + 1) := by omega
    simpa [Nat.add_mul] using Nat.mul_le_mul_right (Twin.star q s d) hle

/-- Exact Erdős–Ko–Rado on `Fin n` for `1 ≤ m` and `2m ≤ n`, proved from `ls_two`
and `twinEndBridge`. -/
theorem ekr_fin {n m : ℕ} (hm : 1 ≤ m) (hnm : 2 * m ≤ n)
    {F : Family n} (u : ∀ A ∈ F, A.card = m)
    (inter : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B) :
    F.card ≤ (n - 1).choose (m - 1) := by
  have emc : f n m 2 = emcBound n m 2 := twinEndBridge (by omega) hm (ls_two m hm) n (by omega)
  have no2 : ¬ F.HasHypergraphMatching 2 := by
    rintro ⟨M, sub, card2, pair⟩
    obtain ⟨A, B, ne, rfl⟩ := card_eq_two.mp card2
    have hA : A ∈ F := sub (mem_insert_self _ _)
    have hB : B ∈ F := sub (mem_insert_of_mem (mem_singleton_self _))
    exact inter A hA B hB (pair (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) ne)
  have hle : F.card ≤ f n m 2 := by
    let : DecidablePred (fun A : Family n => ¬ A.HasHypergraphMatching 2) :=
      fun _ => Classical.propDecidable _
    unfold f Hypergraph.extremalNumber
    apply le_sup
    exact mem_filter.mpr ⟨mem_powerset.mpr fun A hA => in_layer.mpr (u A hA), no2⟩
  rw [emc] at hle
  unfold emcBound at hle
  have hstar : n.choose m - (n - 2 + 1).choose m = (n - 1).choose (m - 1) := by
    cases n with
    | zero => omega
    | succ n' =>
      cases m with
      | zero => omega
      | succ m' =>
        rw [show n' + 1 - 2 + 1 = n' by omega, show n' + 1 - 1 = n' by omega,
          show m' + 1 - 1 = m' by omega, Nat.choose_succ_succ', Nat.add_sub_cancel]
  have hclq : (m * 2 - 1).choose m ≤ (n - 1).choose (m - 1) := by
    have hsym : (2 * m - 1).choose m = (2 * m - 1).choose (m - 1) := by
      have s := Nat.choose_symm (show m ≤ 2 * m - 1 by omega)
      rw [show 2 * m - 1 - m = m - 1 by omega] at s
      exact s.symm
    rw [Nat.mul_comm, hsym]
    exact Nat.choose_le_choose (m - 1) (by omega)
  rw [hstar] at hle
  exact hle.trans (max_le hclq le_rfl)

/-- Exact Erdős–Ko–Rado on an arbitrary subset `S : Finset (Fin q)` with `2m ≤ S.card`. -/
theorem ekr_subset {q m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin q)} (hS : 2 * m ≤ S.card)
    {F : Family q} (sub : F ⊆ S.powersetCard m)
    (inter : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B) :
    F.card ≤ (S.card - 1).choose (m - 1) := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let lift : Finset (Fin q) → Finset (Fin S.card) :=
    fun A => A.attach.filterMap (fun x => if h : x.1 ∈ S then some (e ⟨x.1, h⟩) else none)
      (by
        intro a b c ha hb
        split_ifs at ha hb with h1 h2
        · simp only [Option.mem_def, Option.some.injEq] at ha hb
          have heq := e.injective (ha.trans hb.symm)
          exact Subtype.ext (congrArg (fun x : S => x.1) heq)
        · simp at hb
        · simp at ha
        · simp at ha)
  let F' : Family S.card := F.image lift
  have hmem_lift : ∀ {A : Finset (Fin q)}, A ⊆ S →
      ∀ y : Fin S.card, y ∈ lift A ↔ (e.symm y).1 ∈ A := by
    intro A hAS y
    simp only [lift, mem_filterMap, mem_attach, true_and]
    constructor
    · rintro ⟨⟨x, hxA⟩, h⟩
      split_ifs at h with hxS
      · have hy := Option.some.inj h
        subst hy
        simpa using hxA
    · intro hyA
      refine ⟨⟨(e.symm y).1, hyA⟩, ?_⟩
      simp [(e.symm y).2]
  have hcard_lift : ∀ A ∈ F, (lift A).card = m := by
    intro A hA
    obtain ⟨hAS, hAc⟩ := mem_powersetCard.mp (sub hA)
    have hbij : (lift A).card = A.card := by
      refine Finset.card_bij (fun y _ => (e.symm y).1) ?_ ?_ ?_
      · intro y hy; exact (hmem_lift hAS y).mp hy
      · intro y₁ _ y₂ _ eq; exact e.symm.injective (Subtype.ext eq)
      · intro x hx
        exact ⟨e ⟨x, hAS hx⟩, (hmem_lift hAS _).mpr (by simpa using hx), by simp⟩
    exact hbij.trans hAc
  have hinj : Set.InjOn lift F := by
    intro A hA B hB eq
    have hAS := (mem_powersetCard.mp (sub hA)).1
    have hBS := (mem_powersetCard.mp (sub hB)).1
    ext x
    by_cases hxS : x ∈ S
    · have h1 := hmem_lift hAS (e ⟨x, hxS⟩)
      have h2 := hmem_lift hBS (e ⟨x, hxS⟩)
      simp only [Equiv.symm_apply_apply] at h1 h2
      rw [← h1, eq, h2]
    · exact ⟨fun h => (hxS (hAS h)).elim, fun h => (hxS (hBS h)).elim⟩
  have hcard_eq : F'.card = F.card := card_image_of_injOn hinj
  rw [← hcard_eq]
  apply ekr_fin hm hS
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    exact hcard_lift A hA
  · intro A' hA' B' hB' hdisj
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    have hAS := (mem_powersetCard.mp (sub hA)).1
    have hBS := (mem_powersetCard.mp (sub hB)).1
    apply inter A hA B hB
    rw [disjoint_left]
    intro x hxA hxB
    have yA : e ⟨x, hAS hxA⟩ ∈ lift A := (hmem_lift hAS _).mpr (by simpa using hxA)
    have yB : e ⟨x, hAS hxA⟩ ∈ lift B := (hmem_lift hBS _).mpr (by simpa using hxB)
    exact disjoint_left.mp hdisj yA yB

/-! ## 3. Explicit All-Rank EKR-Forced Fractional Dual for `LS(3, r)` -/

/-- Upper shadow `∂⁺H` on layer `r`. -/
noncomputable def upperShadow {q : ℕ} (r : ℕ) (H : Family q) : Family q := by
  classical
  exact (layer q r).filter fun B => ∃ Y ∈ H, Y ⊆ B

/-- Forced missing vertices `F(H) = {B ∈ layer q r : ν(H|_{Q \ B}) ≥ 2}`. -/
noncomputable def forcedSet {q : ℕ} (r : ℕ) (H : Family q) : Family q := by
  classical
  exact (layer q r).filter fun B =>
    ∃ Y ∈ H, ∃ Z ∈ H, Disjoint Y Z ∧ Disjoint B Y ∧ Disjoint B Z

/-- Remaining vertices `R(H) = (layer q r \ ∂⁺H) \ F(H)`. -/
noncomputable def remSet {q : ℕ} (r : ℕ) (H : Family q) : Family q := by
  classical
  exact (layer q r \ upperShadow r H) \ forcedSet r H

/-- Ordered forbidden pairs inside `R(H)`: `{(B, C) ∈ R × R : B ∩ C = ∅, (B ∪ C)ᶜ ∈ H}`. -/
noncomputable def remEdges {q : ℕ} (r : ℕ) (H : Family q) :
    Finset (Finset (Fin q) × Finset (Fin q)) := by
  classical
  exact ((remSet r H).product (remSet r H)).filter fun p =>
    Disjoint p.1 p.2 ∧ (p.1 ∪ p.2)ᶜ ∈ H

private lemma guard_forced_miss {q r : ℕ} (hr : 2 ≤ r) (pop : q = 3 * r - 1)
    {G H : Family q} (uh : ∀ Y ∈ H, Y.card = r - 1)
    (ins : Completes G H)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2) :
    forcedSet r H ⊆ layer q r \ G := by
  classical
  intro B hB
  obtain ⟨hBL, Y, hY, Z, hZ, dYZ, dBY, dBZ⟩ := mem_filter.mp hB
  refine mem_sdiff.mpr ⟨hBL, fun hBG => ?_⟩
  have hcap : (B ∪ Y ∪ Z).card < q := by
    have c1 := (card_union_le (B ∪ Y) Z).trans (Nat.add_le_add_right (card_union_le B Y) Z.card)
    rw [in_layer.mp hBL, uh Y hY, uh Z hZ] at c1
    omega
  have hpos : 0 < (B ∪ Y ∪ Z)ᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  simp only [mem_compl, mem_union, not_or] at hx
  have dBZ' : Disjoint B (insert x Z) := disjoint_insert_right.mpr ⟨hx.1.1, dBZ⟩
  have neBZ' : B ≠ insert x Z :=
    dBZ'.ne (card_pos.mp (by rw [in_layer.mp hBL]; omega : 0 < B.card)).ne_empty
  have dZ'Y : Disjoint (insert x Z) Y := disjoint_insert_left.mpr ⟨hx.1.2, dYZ.symm⟩
  exact guard Y hY (outside_pair hBG (ins Z hZ x hx.2) neBZ' dBZ' dBY dZ'Y)

/-- **Unconditional All-Rank EKR-Forced Fractional Dual for `LS(3, r)`.**
For EVERY `r ≥ 2` and EVERY admissible `(G, H)` on `Q = [3r - 1]` (no shifting
needed!), with `k_r = (2r - 2).choose (r - 2)`:
  `2 * k_r * |F(H)| + |remEdges(H)| ≤ 2 * k_r * |layer q r \ G|`. -/
theorem ekr_forced_dual_bound {q r : ℕ} (hr : 2 ≤ r) (pop : q = 3 * r - 1)
    {G H : Family q} (uh : ∀ Y ∈ H, Y.card = r - 1)
    (ins : Completes G H)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2) :
    2 * (2 * r - 2).choose (r - 2) * (forcedSet r H).card + (remEdges r H).card ≤
      2 * (2 * r - 2).choose (r - 2) * (layer q r \ G).card := by
  classical
  let D := layer q r \ G
  let F := forcedSet r H
  let R := remSet r H
  let E := remEdges r H
  let kr := (2 * r - 2).choose (r - 2)
  have hF_sub : F ⊆ D := guard_forced_miss hr pop uh ins guard
  have hD_split : F.card + (D \ F).card = D.card := by
    rw [add_comm, card_sdiff_add_card_eq_card hF_sub]
  -- Every ordered edge (B, C) ∈ E has B ∉ G or C ∉ G, and B, C ∈ R ⊆ layer q r \ F.
  let EL := E.filter fun p => p.1 ∈ D \ F
  let ER := E.filter fun p => p.2 ∈ D \ F
  have hE_cover : E ⊆ EL ∪ ER := by
    intro p hp
    obtain ⟨hprod, hdisj, hmemH⟩ := mem_filter.mp hp
    obtain ⟨hp1R, hp2R⟩ := mem_product.mp hprod
    have hp1L : p.1 ∈ layer q r := (mem_sdiff.mp (mem_sdiff.mp hp1R).1).1
    have hp2L : p.2 ∈ layer q r := (mem_sdiff.mp (mem_sdiff.mp hp2R).1).1
    have hp1nF : p.1 ∉ F := (mem_sdiff.mp hp1R).2
    have hp2nF : p.2 ∉ F := (mem_sdiff.mp hp2R).2
    by_cases h1 : p.1 ∉ G
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp1L, h1⟩, hp1nF⟩⟩)
    · push Not at h1
      by_cases h2 : p.2 ∉ G
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp2L, h2⟩, hp2nF⟩⟩)
      · push Not at h2
        have ne12 : p.1 ≠ p.2 :=
          hdisj.ne (card_pos.mp (by rw [in_layer.mp hp1L]; omega : 0 < p.1.card)).ne_empty
        have d1 : Disjoint p.1 (p.1 ∪ p.2)ᶜ :=
          disjoint_compl_right.mono_right (compl_le_compl subset_union_left)
        have d2 : Disjoint p.2 (p.1 ∪ p.2)ᶜ :=
          disjoint_compl_right.mono_right (compl_le_compl subset_union_right)
        exact (guard _ hmemH (outside_pair h1 h2 ne12 hdisj d1 d2)).elim
  -- For any B ∈ R, the fiber {p ∈ E : p.1 = B} injects into H|_{Bᶜ}, which is intersecting on
  -- Bᶜ (card 2r - 1), hence has size ≤ kr = (2r - 2).choose (r - 2) by EKR!
  have hdeg : ∀ B ∈ R, (E.filter fun p => p.1 = B).card ≤ kr := by
    intro B hBR
    have hBL : B ∈ layer q r := (mem_sdiff.mp (mem_sdiff.mp hBR).1).1
    have hBnF : B ∉ F := (mem_sdiff.mp hBR).2
    have hBc : Bᶜ.card = 2 * r - 1 := by
      rw [card_compl, Fintype.card_fin, in_layer.mp hBL, pop]; omega
    let HB := H.filter fun Y => Disjoint B Y
    have h_inj : (E.filter fun p => p.1 = B).card ≤ HB.card := by
      apply card_le_card_of_injOn (fun p => (p.1 ∪ p.2)ᶜ)
      · intro p hp
        obtain ⟨hpE, hp1⟩ := mem_filter.mp hp
        obtain ⟨_, _, hmemH⟩ := mem_filter.mp hpE
        refine mem_filter.mpr ⟨hmemH, ?_⟩
        rw [← hp1]
        exact disjoint_compl_right.mono_right (compl_le_compl subset_union_left)
      · intro p₁ h1 p₂ h2 eq
        obtain ⟨hp1E, rfl⟩ := mem_filter.mp h1
        obtain ⟨hp2E, hp2B⟩ := mem_filter.mp h2
        obtain ⟨_, hd1, _⟩ := mem_filter.mp hp1E
        obtain ⟨_, hd2, _⟩ := mem_filter.mp hp2E
        have hunion : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := compl_injective eq
        have h2eq : p₁.2 = p₂.2 := by
          rw [hp2B] at hunion hd2
          ext x
          constructor
          · intro hx
            have hmem : x ∈ p₁.1 ∪ p₂.2 := hunion ▸ mem_union_right _ hx
            rcases mem_union.mp hmem with h | h
            · exact (disjoint_left.mp hd1 h hx).elim
            · exact h
          · intro hx
            have hmem : x ∈ p₁.1 ∪ p₁.2 := hunion.symm ▸ mem_union_right _ hx
            rcases mem_union.mp hmem with h | h
            · exact (disjoint_left.mp hd2 h hx).elim
            · exact h
        exact Prod.ext hp2B.symm h2eq
    have hHB_sub : HB ⊆ Bᶜ.powersetCard (r - 1) := by
      intro Y hY
      obtain ⟨hYH, hdisj⟩ := mem_filter.mp hY
      exact mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_left.mpr hdisj, uh Y hYH⟩
    have hHB_inter : ∀ Y ∈ HB, ∀ Z ∈ HB, ¬ Disjoint Y Z := by
      intro Y hY Z hZ dYZ
      obtain ⟨hYH, dBY⟩ := mem_filter.mp hY
      obtain ⟨hZH, dBZ⟩ := mem_filter.mp hZ
      exact hBnF (mem_filter.mpr ⟨hBL, Y, hYH, Z, hZH, dYZ, dBY, dBZ⟩)
    have hekr := ekr_subset (m := r - 1) (by omega) (by rw [hBc]; omega) hHB_sub hHB_inter
    rw [hBc, show 2 * r - 1 - 1 = 2 * r - 2 by omega, show r - 1 - 1 = r - 2 by omega] at hekr
    exact h_inj.trans hekr
  -- Bound |EL| ≤ |D \ F| * kr via fiber decomposition over p.1
  have hEL_le : EL.card ≤ (D \ F).card * kr := by
    have hfib : EL.card = ∑ B ∈ D \ F, (EL.filter fun p => p.1 = B).card := by
      rw [← card_biUnion]
      · congr 1
        ext p
        simp only [mem_biUnion, mem_filter]
        exact ⟨fun h => ⟨p.1, (mem_filter.mp h).2, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro B₁ _ B₂ _ hne
        exact disjoint_left.mpr fun p h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hfib]
    calc
      ∑ B ∈ D \ F, (EL.filter fun p => p.1 = B).card
        ≤ ∑ _B ∈ D \ F, kr := by
            refine sum_le_sum fun B _ => ?_
            by_cases hBR : B ∈ R
            · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hdeg B hBR)
            · have hempty : (EL.filter fun p => p.1 = B) = ∅ := by
                ext p
                simp only [mem_filter, notMem_empty, iff_false, not_and]
                intro hpEL hp1
                have hp1R : p.1 ∈ R := (mem_product.mp (mem_filter.mp (mem_filter.mp hpEL).1).1).1
                exact hBR (hp1 ▸ hp1R)
              rw [hempty, card_empty]
              exact Nat.zero_le _
      _ = (D \ F).card * kr := by simp
  -- Symmetry: |ER| = |EL| via Prod.swap
  have hER_eq : ER.card = EL.card := by
    apply card_bij (fun p _ => p.swap)
    · intro p hp
      obtain ⟨hpE, hp2⟩ := mem_filter.mp hp
      obtain ⟨hprod, hdisj, hmemH⟩ := mem_filter.mp hpE
      obtain ⟨h1R, h2R⟩ := mem_product.mp hprod
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2R, h1R⟩, hdisj.symm, ?_⟩, hp2⟩
      simpa [union_comm] using hmemH
    · intro p₁ _ p₂ _ eq; exact Prod.swap_injective eq
    · intro p hp
      obtain ⟨hpE, hp1⟩ := mem_filter.mp hp
      obtain ⟨hprod, hdisj, hmemH⟩ := mem_filter.mp hpE
      obtain ⟨h1R, h2R⟩ := mem_product.mp hprod
      refine ⟨p.swap, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2R, h1R⟩, hdisj.symm, ?_⟩, hp1⟩, by simp⟩
      simpa [union_comm] using hmemH
  have hE_le : E.card ≤ 2 * kr * (D \ F).card := by
    have h1 := (card_le_card hE_cover).trans (card_union_le EL ER)
    rw [hER_eq] at h1
    nlinarith
  have hmul := Nat.mul_le_mul_left (2 * kr) hD_split.le
  linarith

/-- **Sharpened Intersecting Lower-Family Bound (all `r ≥ 2`, no shifting).**
When `H` is intersecting (`ν(H) ≤ 1`), every complementary pair of `Q \ Y` (`Y ∈ H`)
lies in `remEdges`, so `ekr_forced_dual_bound` immediately strengthens `K3Chord.guard_incidence`
from `2|H| ≤ |missing|` to `(2r - 1)|H| ≤ (r - 1)|missing|`. -/
theorem intersecting_ekr_sharpened {q r : ℕ} (hr : 2 ≤ r) (pop : q = 3 * r - 1)
    {G H : Family q} (uh : ∀ Y ∈ H, Y.card = r - 1)
    (ins : Completes G H)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    (inter : ∀ Y ∈ H, ∀ Z ∈ H, ¬ Disjoint Y Z) :
    (2 * r - 1) * H.card ≤ (r - 1) * (layer q r \ G).card := by
  classical
  have hdual := ekr_forced_dual_bound hr pop uh ins guard
  have hF_empty : (forcedSet r H).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro B hB
    obtain ⟨_, Y, hY, Z, hZ, dYZ, _, _⟩ := mem_filter.mp hB
    exact inter Y hY Z hZ dYZ
  -- Every (Y, B) with Y ∈ H and B ⊆ Yᶜ, |B| = r gives an ordered edge (B, Yᶜ \ B) ∈ remEdges r H
  have hE_ge : H.card * (2 * r).choose r ≤ (remEdges r H).card := by
    let P := H.biUnion fun Y => (Yᶜ.powersetCard r).image fun B => (B, Yᶜ \ B)
    have hP_sub : P ⊆ remEdges r H := by
      intro p hp
      obtain ⟨Y, hY, hpY⟩ := mem_biUnion.mp hp
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hpY
      obtain ⟨hBYc, hBc⟩ := mem_powersetCard.mp hB
      have hYc_card : Yᶜ.card = 2 * r := by
        rw [card_compl, Fintype.card_fin, uh Y hY, pop]; omega
      have hCc : (Yᶜ \ B).card = r := by rw [card_sdiff_of_subset hBYc, hYc_card, hBc]; omega
      have hdisj : Disjoint B (Yᶜ \ B) := disjoint_sdiff_self_right
      have hunion : (B ∪ (Yᶜ \ B))ᶜ = Y := by
        rw [union_sdiff_of_subset hBYc, compl_compl]
      have hnotS : ∀ X : Finset (Fin q), X ⊆ Yᶜ → X ∉ upperShadow r H := by
        intro X hXY hXS
        obtain ⟨_, Z, hZH, hZX⟩ := mem_filter.mp hXS
        exact inter Y hY Z hZH (subset_compl_iff_disjoint_left.mp (hZX.trans hXY))
      have hnotF : ∀ X : Finset (Fin q), X ∉ forcedSet r H := by
        intro X hXF
        obtain ⟨_, A₁, hA₁, A₂, hA₂, dA, _, _⟩ := mem_filter.mp hXF
        exact inter A₁ hA₁ A₂ hA₂ dA
      have hBR : B ∈ remSet r H :=
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨in_layer.mpr hBc, hnotS B hBYc⟩, hnotF B⟩
      have hCR : Yᶜ \ B ∈ remSet r H :=
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨in_layer.mpr hCc, hnotS _ sdiff_subset⟩, hnotF _⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hBR, hCR⟩, hdisj, by dsimp; rwa [hunion]⟩
    have hP_card : P.card = H.card * (2 * r).choose r := by
      rw [card_biUnion]
      · trans ∑ _Y ∈ H, (2 * r).choose r
        · refine sum_congr rfl fun Y hY => ?_
          rw [card_image_of_injOn (fun B₁ _ B₂ _ eq => congrArg Prod.fst eq),
            card_powersetCard, card_compl, Fintype.card_fin, uh Y hY, pop]
          congr 1; omega
        · simp
      · intro Y₁ hY₁ Y₂ hY₂ hne
        refine disjoint_left.mpr fun p hp1 hp2 => ?_
        obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hp1
        obtain ⟨B₂, hB₂, hpeq⟩ := mem_image.mp hp2
        have h1 : (B₁ ∪ (Y₁ᶜ \ B₁))ᶜ = Y₁ := by
          rw [union_sdiff_of_subset (mem_powersetCard.mp hB₁).1, compl_compl]
        have h2 : (B₂ ∪ (Y₂ᶜ \ B₂))ᶜ = Y₂ := by
          rw [union_sdiff_of_subset (mem_powersetCard.mp hB₂).1, compl_compl]
        have h3 : (B₁ ∪ (Y₁ᶜ \ B₁))ᶜ = (B₂ ∪ (Y₂ᶜ \ B₂))ᶜ := by
          have := congrArg (fun x : Finset (Fin q) × Finset (Fin q) => (x.1 ∪ x.2)ᶜ) hpeq
          exact this.symm
        exact hne (h1.symm.trans (h3.trans h2))
    exact hP_card ▸ card_le_card hP_sub
  -- Binomial identity: (r - 1) * (2r).choose r = 2 * (2r - 1) * (2r - 2).choose (r - 2)
  have hbinom : (r - 1) * (2 * r).choose r = 2 * (2 * r - 1) * (2 * r - 2).choose (r - 2) := by
    have step1 : (2 * r).choose r = 2 * (2 * r - 1).choose (r - 1) := by
      have s := Nat.choose_succ_succ (2 * r - 1) (r - 1)
      rw [show (2 * r - 1).succ = 2 * r by omega, show (r - 1).succ = r by omega] at s
      have sym := Nat.choose_symm (show r ≤ 2 * r - 1 by omega)
      rw [show 2 * r - 1 - r = r - 1 by omega] at sym
      omega
    have step2 : (r - 1) * (2 * r - 1).choose (r - 1) = (2 * r - 1) * (2 * r - 2).choose (r - 2) := by
      have s := Nat.add_one_mul_choose_eq (2 * r - 2) (r - 2)
      rw [show 2 * r - 2 + 1 = 2 * r - 1 by omega, show r - 2 + 1 = r - 1 by omega] at s
      linarith
    rw [step1]
    linarith
  rw [hF_empty, Nat.mul_zero, Nat.zero_add] at hdual
  have hcomb : H.card * (2 * r).choose r ≤ 2 * (2 * r - 2).choose (r - 2) * (layer q r \ G).card :=
    hE_ge.trans hdual
  have hkr_pos : 0 < 2 * (2 * r - 2).choose (r - 2) :=
    Nat.mul_pos (by decide) (Nat.choose_pos (by omega))
  apply Nat.le_of_mul_le_mul_left _ hkr_pos
  have hmul := Nat.mul_le_mul_left (r - 1) hcomb
  nlinarith [hbinom]

end Erdos1020.LS3Hall

#print axioms Erdos1020.LS3Hall.bipartite_matching_cover_bound
#print axioms Erdos1020.LS3Hall.ls_two
#print axioms Erdos1020.LS3Hall.ekr_fin
#print axioms Erdos1020.LS3Hall.ekr_subset
#print axioms Erdos1020.LS3Hall.ekr_forced_dual_bound
#print axioms Erdos1020.LS3Hall.intersecting_ekr_sharpened
