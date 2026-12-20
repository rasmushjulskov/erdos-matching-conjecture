import Erdos1020General.TwinEndBridge

/-! Strict star bounds and the upper shadow. All ranks are on the same ground set.
The upper-shadow construction adapts HighShadow (Rasmus Hjulskov, 2026,
MIT notice in TwinColex.lean). The shadow argument is the fractional form of strict Kruskal–Katona, via Twin.link_chord. -/

namespace Erdos1020
open Finset Twin

def starSize (k n r : ℕ) := star n (k-1) r

variable {k n r b : ℕ} {F : Family n}

def Covered (k : ℕ) (F : Family n) : Prop :=
  ∃ T : Finset (Fin n), T.card = k-1 ∧ ∀ a ∈ F, ¬ Disjoint a T

def IsStar (k r : ℕ) (F : Family n) : Prop :=
  ∃ T : Finset (Fin n), T.card = k-1 ∧ ∀ a, a ∈ F ↔ a.card = r ∧ ¬ Disjoint a T

/-- At or above the star size the only admissible families are full stars. -/
def StarUnique (k n r : ℕ) : Prop :=
  ∀ F : Family n, (∀ a ∈ F, a.card = r) → ¬ F.HasHypergraphMatching k →
    starSize k n r ≤ F.card → IsStar k r F

private lemma model (T : Finset (Fin n)) (ht : T.card = k-1) (r : ℕ) :
    ∃ G : Family n, G.card = starSize k n r ∧
      ∀ a, a ∈ G ↔ a.card = r ∧ ¬ Disjoint a T := by
  refine ⟨layer n r \ Tᶜ.powersetCard r, ?_, ?_⟩
  · rw [card_sdiff_of_subset (show Tᶜ.powersetCard r ⊆ layer n r from fun _ m =>
      in_layer.mpr (mem_powersetCard.mp m).2), layer_size, card_powersetCard, card_compl,
      Fintype.card_fin, ht]
    rfl
  · intro a
    rw [mem_sdiff, in_layer, mem_powersetCard, subset_compl_iff_disjoint_left, disjoint_comm]
    tauto

theorem IsStar.card (h : IsStar k r F) : F.card = starSize k n r := by
  obtain ⟨T, ht, m⟩ := h
  obtain ⟨G, sz, e⟩ := model T ht r
  rwa [show F = G by ext a; rw [m, e]]

theorem Covered.full (h : Covered k F) (u : ∀ a ∈ F, a.card = r)
    (big : starSize k n r ≤ F.card) : IsStar k r F := by
  obtain ⟨T, ht, hit⟩ := h
  obtain ⟨G, sz, e⟩ := model T ht r
  have sub : F ⊆ G := fun a m => (e a).mpr ⟨u a m, hit a m⟩
  exact ⟨T, ht, (eq_of_subset_of_card_le sub (sz.le.trans big)).symm ▸ e⟩

theorem StarUnique.le (h : StarUnique k n r) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) : F.card ≤ starSize k n r := by
  rcases le_total F.card (starSize k n r) with small | big
  · exact small
  exact (h F u free big).card.le

theorem StarUnique.eq_iff (h : StarUnique k n r) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) : F.card = starSize k n r ↔ IsStar k r F :=
  ⟨fun e => h F u free e.ge, IsStar.card⟩

theorem StarUnique.margin (h : StarUnique k n r) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) (unc : ¬ Covered k F) :
    F.card < starSize k n r := by
  by_contra! big
  obtain ⟨T, ht, e⟩ := h F u free big
  exact unc ⟨T, ht, fun a m => ((e a).mp m).2⟩

def upperShadow (r : ℕ) (F : Family n) : Family n :=
  (layer n (r+1)).filter fun b => ∃ a ∈ F, a ⊆ b

/-- Positive rank is necessary. Distinct disjoint extensions have distinct witnesses. -/
theorem upperShadow_free (hr : 1 ≤ r) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) : ¬ (upperShadow r F).HasHypergraphMatching k := by
  rintro ⟨M, sub, num, ds⟩
  have pick : ∀ b ∈ M, ∃ a ∈ F, a ⊆ b := fun _ h => (mem_filter.mp (sub h)).2
  choose! g hg inc using pick
  have inj : Set.InjOn g (M : Set (Finset (Fin n))) := by
    intro b hb c hc eq
    by_contra ne
    obtain ⟨x, hx⟩ := card_pos.mp ((u _ (hg b hb)).symm ▸ hr : 0 < (g b).card)
    have d := (ds hb hc ne).mono (inc b hb) (inc c hc)
    exact disjoint_left.mp d hx (eq ▸ hx)
  apply free
  refine ⟨M.image g, ?_, (card_image_iff.mpr inj).trans num, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact hg b hb
  intro a ha b hb ne
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  exact (ds hx hy fun e => ne (congrArg g e)).mono (inc x hx) (inc y hy)

theorem upperShadow_uncovered (room : r + (k-1) < n) (u : ∀ a ∈ F, a.card = r)
    (unc : ¬ Covered k F) : ¬ Covered k (upperShadow r F) := by
  rintro ⟨T, t, hit⟩
  apply unc
  refine ⟨T, t, ?_⟩
  intro a ha dis
  have small : (a ∪ T).card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint dis, u _ ha, t]
    exact room
  obtain ⟨x, _, out⟩ := exists_mem_notMem_of_card_lt_card small
  rw [mem_union, not_or] at out
  exact hit (insert x a) (mem_filter.mpr ⟨in_layer.mpr (by rw [card_insert_of_notMem out.1,
    u _ ha]), a, ha, subset_insert _ _⟩) (disjoint_insert_left.mpr ⟨out.2, dis⟩)

/-- Strict binomial shadow bound. Interpolate between b and n with
a positive weight on n small enough to cost at most one extra set. -/
theorem strict_shadow (hr : 1 ≤ r) (room : r+1 ≤ b) (bn : b < n)
    (u : (F : Set (Finset (Fin n))).Sized (r+1)) (many : b.choose (r+1) < F.card) :
    b.choose r < (Finset.shadow F).card := by
  let p := n.choose (r+1)
  have line : 1 * n.choose (r+1) + p * b.choose (r+1) ≤ (1+p) * F.card := by
    have h := Nat.mul_le_mul_left p (show b.choose (r+1)+1 ≤ F.card from many)
    unfold p at *
    linarith only [h, Nat.zero_le F.card]
  have low := shadow_chord room bn u many.le line
  have gt : b.choose r < n.choose r := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    apply lt_of_lt_of_le _ (Nat.choose_le_choose (d+1) bn)
    rw [Nat.choose_succ_succ']
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  by_contra! h
  linarith only [gt, low, Nat.mul_le_mul_left (1+p) h]

/-- Use the fraction |∇F| / (1 + |∇F|) in the shadow chord. A strict deficit
at the upper rank forces a strict deficit below, even when it is just one. -/
theorem shadow_down_one (hk : 2 ≤ k) (hr : 1 ≤ r) (room : r+1 ≤ n-(k-1))
    (top : StarUnique k n (r+1)) : StarUnique k n r := by
  intro F u free big
  apply Covered.full _ u big
  by_contra unc
  let G := upperShadow r F
  have ug : ∀ a ∈ G, a.card = r+1 := fun _ m => in_layer.mp (mem_filter.mp m).1
  have small : G.card < star n (k-1) (r+1) :=
    top.margin ug (upperShadow_free hr u free) (upperShadow_uncovered (by omega) u unc)
  have ins : Completes G F := fun a ha x hx =>
    mem_filter.mpr ⟨in_layer.mpr (by rw [card_insert_of_notMem hx, u _ ha]), a, ha, subset_insert _ _⟩
  have bound := link_chord room (by omega) (show 0 < 1+G.card by omega) ug u ins
    (by rw [Nat.mul_comm G.card]; exact Nat.mul_le_mul_right _ (by omega))
  change star n (k-1) r ≤ F.card at big
  have pos : 0 < star n (k-1) r := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    have h := Nat.choose_le_choose (d+1) (show n-(k-1)+1 ≤ n by omega)
    rw [Nat.choose_succ_succ'] at h
    have := Nat.choose_pos (show d ≤ n-(k-1) by omega)
    exact Nat.sub_pos_of_lt ((Nat.lt_add_of_pos_left this).trans_le h)
  exact (Nat.mul_lt_mul_of_pos_right (show G.card < 1+G.card by omega) pos).not_ge
    ((Nat.mul_le_mul_left _ big).trans bound)

theorem shadow_down_all (hk : 2 ≤ k) (hr : 1 ≤ r) (le : r ≤ b) (room : b ≤ n-(k-1))
    (top : StarUnique k n b) : StarUnique k n r := by
  induction b, le using Nat.le_induction with
  | base => exact top
  | succ b hb ih => exact ih (by omega) (shadow_down_one hk (by omega) room top)

end Erdos1020

#print axioms Erdos1020.model
