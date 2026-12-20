import Erdos1020General.ReverseClique

/-! Lift a classification for shifted families to arbitrary labelled
families, also when the two candidates have equal cardinalities. -/

namespace Erdos1020.Rigidity
open Finset Twin
open scoped FinsetFamily
variable {n k r : ℕ} {F : Family n} {i j : Fin n}

lemma unchanged_family (h : ¬ ∃ a ∈ F, j ∈ a ∧ i ∉ a ∧ insert i (a.erase j) ∉ F) :
    F = 𝓒 {i} {j} F := by
  apply eq_of_subset_of_card_le _ (UV.card_compression _ _ _).le
  intro X hx
  refine UV.mem_compression.mpr (.inl ⟨hx,?_⟩)
  by_cases test : Disjoint ({i} : Finset (Fin n)) X ∧ ({j} : Finset (Fin n)) ≤ X
  · have xi := disjoint_singleton_left.mp test.1
    have xj := singleton_subset_iff.mp test.2
    rw [slide xj xi]
    exact by_contra (fun no => h ⟨X,hx,xj,xi,no⟩)
  rwa [UV.compress,ite_eq_right test]

theorem reverse (hk : 3 ≤ k) (hr : 2 ≤ r) (pop : k*r ≤ n) : Reverse n k r := by
  intro F u free i j _ g
  by_cases eff : ∃ a ∈ F, j ∈ a ∧ i ∉ a ∧ insert i (a.erase j) ∉ F
  · obtain ⟨a,ha,hj,hi,out⟩ := eff
    rcases g with clique | full
    · exact .inl (reverse_clique hk (by omega) u free ha hj hi out clique)
    have room : 2*(r-1) < n-k := by
      have h := Nat.mul_le_mul_right (r-1) hk
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at h
      omega
    exact .inr (reverse_star (by omega) (by omega) pop room u free ha hj hi out full)
  rwa [unchanged_family eff]

theorem from_shifted (back : Reverse n k r)
    (test : ∀ F : Family n, IsLeftShifted F → (∀ X ∈ F, X.card = r) →
      ¬ F.HasHypergraphMatching k → F.card = emcBound n r k → Model k r F) :
    Statement n k r := by
  intro F u free eq
  by_contra bad
  let P (G : Family n) := (∀ X ∈ G, X.card = r) ∧ ¬ G.HasHypergraphMatching k ∧ ¬ Model k r G
  have stable : ∀ W, P W → ∀ i j : Fin n, i < j → ∀ a ∈ W, j ∈ a → i ∉ a →
      insert i (a.erase j) ∉ W → P (𝓒 {i} {j} W) := by
    rintro W ⟨v,safe,fail⟩ i j lt _ _ _ _ _
    have sized : (W : Set (Finset (Fin n))).Sized r := fun _ h => v _ h
    exact ⟨fun _ h => sized.uvCompression (by simp) h,compress_free i j safe,
      fun g => fail (back W v safe i j lt g)⟩
  obtain ⟨G,sz,v,safe,sh,_,_,fail⟩ := shift_free_with P stable F u free ⟨u,free,bad⟩
  exact fail (test G sh v safe (sz.trans eq))

#print axioms reverse
#print axioms from_shifted
end Erdos1020.Rigidity
