import Erdos1020General.TwinSections

/-! The guard is preserved by shifting, for every matching size.
The transposition argument adapts TwinEndGuard by Rasmus Hjulskov
(MIT notice in TwinColex.lean). -/

namespace Erdos1020.Twin
open Finset
variable {n k r : ℕ} {G : Family n} {i j : Fin n} {X : Finset (Fin n)}

/-- A forbidden pair outside a lower set gives a size-two matching. -/
theorem outside_pair {Y Z : Finset (Fin n)} (hx : X ∈ G) (hz : Z ∈ G)
    (ne : X ≠ Z) (d : Disjoint X Z) (dx : Disjoint X Y) (dz : Disjoint Z Y) :
    (G.filter fun A => Disjoint A Y).HasHypergraphMatching 2 := by
  refine ⟨{X,Z}, ?_, card_eq_two.mpr ⟨_, _, ne, rfl⟩, ?_⟩
  · rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨hx,dx⟩, mem_filter.mpr ⟨hz,dz⟩⟩
  intro A hA B hB ab
  simp only [mem_coe, mem_insert, mem_singleton] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    first | exact (ab rfl).elim | exact d | exact d.symm

private def transpose (i j : Fin n) (X : Finset (Fin n)) :=
  X.map (Equiv.swap i j).toEmbedding

private lemma twice_swap (X : Finset (Fin n)) : transpose i j (transpose i j X) = X := by
  rw [transpose, transpose, map_map, ← Equiv.trans_toEmbedding, Equiv.swap_swap]
  simp

private lemma swap_in (hi : i ∉ X) (hj : j ∈ X) :
    transpose i j X = insert i (X.erase j) := by
  have ne : j ≠ i := fun e => hi (e ▸ hj)
  ext z
  rw [transpose, mem_map_equiv, Equiv.symm_swap]
  by_cases zi : z = i
  · subst z; simp [hj]
  by_cases zj : z = j
  · subst z; simp [ne, hi]
  simp [Equiv.swap_apply_of_ne_of_ne zi zj, zi, zj]

private lemma shift_swap (sh : IsLeftShifted G) (lt : i < j) (m : X ∈ G) (hi : i ∉ X) :
    transpose i j X ∈ G := by
  by_cases hj : j ∈ X
  · rw [swap_in hi hj]
    exact sh i j lt X m hj hi
  suffices transpose i j X = X by rwa [this]
  ext z
  rw [transpose, mem_map_equiv, Equiv.symm_swap]
  by_cases zi : z = i
  · subst z; simp [hi, hj]
  by_cases zj : z = j
  · subst z; simp [hi, hj]
  rw [Equiv.swap_apply_of_ne_of_ne zi zj]

theorem eligible_shifted (sh : IsLeftShifted G) : IsLeftShifted (eligible k r G) := by
  classical
  intro i j lt Y hY hj hi
  obtain ⟨size, ins, free⟩ := mem_filter.mp hY
  rw [← swap_in hi hj]
  refine mem_filter.mpr ⟨in_layer.mpr ?_, ?_, ?_⟩
  · rw [transpose, card_map]
    exact in_layer.mp size
  · intro x hx
    by_cases xj : x = j
    · subst x
      rw [swap_in hi hj, insert_comm, insert_erase hj]
      exact ins i hi
    have xi : x ≠ i := by
      rw [swap_in hi hj] at hx
      exact fun e => hx (e.symm ▸ mem_insert_self _ _)
    have xm : x ∉ Y := by
      rw [swap_in hi hj] at hx
      exact fun m => hx (mem_insert_of_mem (mem_erase.mpr ⟨xj, m⟩))
    have moved := shift_swap sh lt (ins x xm) (by simp [xi.symm, hi])
    simpa [transpose, Equiv.swap_apply_of_ne_of_ne xi xj] using moved
  rintro ⟨M, sub, count, pair⟩
  apply free
  refine ⟨M.image (transpose i j), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨X, m, rfl⟩ := mem_image.mp ha
    obtain ⟨g, d⟩ := mem_filter.mp (sub m)
    have off : i ∉ X := by
      rw [swap_in hi hj] at d
      exact disjoint_left.mp d.symm (mem_insert_self _ _)
    have ds : Disjoint (transpose i j X) (transpose i j (transpose i j Y)) :=
      (disjoint_map _).mpr d
    rw [twice_swap] at ds
    exact mem_filter.mpr ⟨shift_swap sh lt g off, ds⟩
  · rw [card_image_of_injective _ (Function.LeftInverse.injective
      (g := transpose i j) twice_swap), count]
  intro a ha b hb ne
  obtain ⟨X, x, rfl⟩ := mem_image.mp ha
  obtain ⟨Y, y, rfl⟩ := mem_image.mp hb
  exact (disjoint_map _).mpr (pair x y (fun e => ne (congrArg _ e)))

end Erdos1020.Twin

#print axioms Erdos1020.Twin.eligible_shifted
