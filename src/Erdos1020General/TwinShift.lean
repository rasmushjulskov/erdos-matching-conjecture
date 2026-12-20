import Erdos1020General.Definitions
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Tactic.Linarith

/-! Singleton compression for matchings. The transposition argument adapts
RouteSwap from the companion proof. The decreasing sum follows Mathlib's
KruskalKatona compression argument (Bhavik Mehta and Yaël Dillies, Apache 2.0). -/

namespace Erdos1020
open Finset
open scoped FinsetFamily

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def IsLeftShifted {n : ℕ} (F : Family n) : Prop :=
  ∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F

namespace Twin
variable {n k r : ℕ} {F : Family n} {i j : Fin n} {a : Finset (Fin n)}

private def flip (i j : Fin n) (a : Finset (Fin n)) :=
  a.map (Equiv.swap i j).toEmbedding

private lemma twice (a : Finset (Fin n)) : flip i j (flip i j a) = a := by
  rw [flip, flip, map_map, ← Equiv.trans_toEmbedding, Equiv.swap_swap]
  simp

lemma slide (hj : j ∈ a) (hi : i ∉ a) :
    UV.compress {i} {j} a = insert i (a.erase j) := by
  rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.mpr hi)
    (singleton_subset_iff.mpr hj)]
  ext x
  have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
  by_cases h : x = i
  · subst x; simp [ne]
  simp [h, and_comm]

private lemma compress_eq (hi : i ∉ a) : UV.compress {i} {j} a = flip i j a := by
  by_cases hj : j ∈ a
  · rw [slide hj hi]
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    ext x
    rw [flip, mem_map_equiv, Equiv.symm_swap]
    by_cases xi : x = i
    · subst x; simp [hj]
    by_cases xj : x = j
    · subst x; simp [hi, ne]
    simp [Equiv.swap_apply_of_ne_of_ne xi xj, xi, xj]
  rw [UV.compress, ite_eq_right (fun h => hj (singleton_subset_iff.mp h.2))]
  ext x
  rw [flip, mem_map_equiv, Equiv.symm_swap]
  by_cases xi : x = i
  · subst x; simp [hj, hi]
  by_cases xj : x = j
  · subst x; simp [hi, hj]
  rw [Equiv.swap_apply_of_ne_of_ne xi xj]

/-- If one matching edge is new, transpose the two vertices in *every* edge.
All other edges avoid the new vertex and so transpose back into F. -/
theorem compress_free (i j : Fin n) (free : ¬ F.HasHypergraphMatching k) :
    ¬ (𝓒 {i} {j} F).HasHypergraphMatching k := by
  rintro ⟨M, sub, sz, pair⟩
  apply free
  by_cases h : M ⊆ F
  · exact ⟨M, h, sz, pair⟩
  obtain ⟨a, ha, na⟩ := not_subset.mp h
  have ia := singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem (sub ha) na)
  refine ⟨M.image (flip i j), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    rcases UV.mem_compression.mp (sub he) with h | ⟨ne, u, hu, eq⟩
    · have ie : i ∉ e := disjoint_left.mp (pair ha he (fun eq => na (eq.symm ▸ h.1))) ia
      rw [← compress_eq ie]
      exact h.2
    · have iu : i ∉ u := by
        intro m
        rw [UV.compress, ite_eq_right (fun p => disjoint_singleton_left.mp p.1 m)] at eq
        exact ne (eq ▸ hu)
      rw [← eq, compress_eq iu, twice]
      exact hu
  · rw [card_image_of_injective _ (Function.LeftInverse.injective (g := flip i j) twice), sz]
  · intro b hb c hc ne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
    exact (disjoint_map _).mpr (pair hu hv fun h => ne (congrArg _ h))

private def weight (F : Family n) := ∑ a ∈ F, ∑ x ∈ a, x.val

private lemma decreases (lt : i < j) (ha : a ∈ F) (hj : j ∈ a) (hi : i ∉ a)
    (out : insert i (a.erase j) ∉ F) : weight (𝓒 {i} {j} F) < weight F := by
  have ne : {b ∈ F | UV.compress {i} {j} b ∉ F}.Nonempty :=
    ⟨a, mem_filter.mpr ⟨ha, by rwa [slide hj hi]⟩⟩
  rw [UV.compression, weight, weight, sum_union UV.compress_disjoint]
  conv_rhs => rw [← filter_union_filter_not_eq (fun b => UV.compress {i} {j} b ∈ F) F]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  refine sum_lt_sum_of_nonempty ne fun b hb => ?_
  obtain ⟨m, off⟩ := mem_filter.mp hb
  have cond : Disjoint ({i} : Finset (Fin n)) b ∧ ({j} : Finset (Fin n)) ≤ b := by
    by_contra no
    rw [UV.compress, ite_eq_right no] at off
    exact off m
  have jb := singleton_subset_iff.mp cond.2
  have ib := disjoint_singleton_left.mp cond.1
  rw [slide jb ib, sum_insert (fun h => ib (mem_of_mem_erase h))]
  exact (Nat.add_lt_add_right (show i.val < j.val from lt) _).trans_eq
    (add_sum_erase b Fin.val jb)

/-- A property need only be preserved at shifts which actually move a set. -/
theorem shift_free_with (P : Family n → Prop)
    (stable : ∀ W, P W → ∀ i j : Fin n, i < j → ∀ a ∈ W, j ∈ a → i ∉ a →
      insert i (a.erase j) ∉ W → P (𝓒 {i} {j} W))
    (F : Family n) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) (init : P F) :
    ∃ G : Family n, G.card = F.card ∧ (∀ a ∈ G, a.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ IsLeftShifted G ∧ P G := by
  by_cases h : IsLeftShifted F
  · exact ⟨F, rfl, u, free, h, init⟩
  unfold IsLeftShifted at h
  push Not at h
  obtain ⟨i, j, lt, a, ha, hj, hi, out⟩ := h
  have unif : (F : Set (Finset (Fin n))).Sized r := fun _ m => u _ m
  obtain ⟨G, sz, ug, fg, sg, ok⟩ := shift_free_with P stable (𝓒 {i} {j} F)
    (fun _ m => unif.uvCompression (by simp) m) (compress_free i j free)
    (stable F init i j lt a ha hj hi out)
  exact ⟨G, sz.trans (UV.card_compression _ _ _), ug, fg, sg, ok⟩
termination_by weight F
decreasing_by exact decreases lt ha hj hi out

theorem shift_free (F : Family n) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) :
    ∃ G : Family n, G.card = F.card ∧ (∀ a ∈ G, a.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ IsLeftShifted G := by
  obtain ⟨G,sz,ug,fg,sg,_⟩ := shift_free_with (fun _ => True) (by simp) F u free trivial
  exact ⟨G,sz,ug,fg,sg⟩

end Twin
end Erdos1020
#print axioms Erdos1020.Twin.shift_free_with
#print axioms Erdos1020.Twin.shift_free
