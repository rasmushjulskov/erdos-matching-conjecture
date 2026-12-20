import Erdos1020General.TwinTower

/-! # The uniform LS chord implies the Erdős Matching Conjecture

The tower bounds arbitrary matching-free families after singleton compression.
Here we connect that bound to the exact supremum in Definitions, including
the two extremal constructions, the short ground sets, and rank one.
The only conjectural input is the inequality LSStatement at this same k,r.
-/

namespace Erdos1020
open Finset
namespace Twin
variable {n r k q b : ℕ}

private lemma lower_f (F : Family n) (u : ∀ a ∈ F, a.card = r)
    (free : ¬ F.HasHypergraphMatching k) : F.card ≤ f n r k := by
  let : DecidablePred (fun F : Family n => ¬ F.HasHypergraphMatching k) :=
    fun _ => Classical.propDecidable _
  unfold f Hypergraph.extremalNumber
  apply le_sup
  rw [mem_filter, mem_powerset]
  exact ⟨fun _ m => in_layer.mpr (u _ m), free⟩

private lemma upper_f (bound : ∀ F : Family n, (∀ a ∈ F, a.card = r) →
    ¬ F.HasHypergraphMatching k → F.card ≤ b) : f n r k ≤ b := by
  let : DecidablePred (fun F : Family n => ¬ F.HasHypergraphMatching k) :=
    fun _ => Classical.propDecidable _
  unfold f Hypergraph.extremalNumber
  refine Finset.sup_le_iff.mpr fun F h => ?_
  rw [mem_filter] at h
  obtain ⟨m, free⟩ := h
  exact bound F (fun _ ha => in_layer.mp (mem_powerset.mp m ha)) free

private lemma block_exists (h : q ≤ n) : ∃ S : Finset (Fin n), S.card = q := by
  obtain ⟨S, _, sz⟩ := exists_subset_card_eq
    (show q ≤ (univ : Finset (Fin n)).card by simpa)
  exact ⟨S, sz⟩

/-- All r-sets inside any block of fewer than kr points. -/
theorem clique_le (h : q ≤ n) (short : q < k*r) : q.choose r ≤ f n r k := by
  obtain ⟨S, sz⟩ := block_exists h
  rw [← sz, ← card_powersetCard]
  apply lower_f _ (fun _ m => (mem_powersetCard.mp m).2)
  rintro ⟨M, sub, count, pair⟩
  have inside : M.biUnion id ⊆ S := by
    intro x hx
    obtain ⟨a, ha, m⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (sub ha)).1 m
  have u (a : Finset (Fin n)) (m : a ∈ M) : (id a).card = r :=
    (mem_powersetCard.mp (sub m)).2
  have t := card_le_card inside
  have dis : (M : Set (Finset (Fin n))).PairwiseDisjoint id := fun _ ha _ hb ne => pair ha hb ne
  rw [card_biUnion dis, sum_const_nat u, count, sz] at t
  omega

/-- All r-sets meeting a fixed (k−1)-set. Count one or more distinct
outside points per matching edge in the complement of the chosen block. -/
theorem star_le (hk : 1 ≤ k) (h : k-1 ≤ n) : star n (k-1) r ≤ f n r k := by
  obtain ⟨S, sz⟩ := block_exists (Nat.sub_le n (k-1))
  have sub : S.powersetCard r ⊆ layer n r := fun _ m =>
    in_layer.mpr (mem_powersetCard.mp m).2
  have eq : (layer n r \ S.powersetCard r).card = star n (k-1) r := by
    rw [card_sdiff_of_subset sub, layer_size, card_powersetCard, sz, star]
  rw [← eq]
  apply lower_f _ (fun _ m => in_layer.mp (mem_sdiff.mp m).1)
  rintro ⟨M, inc, count, pair⟩
  have dis : (M : Set _).PairwiseDisjoint (fun a => a \ S) := by
    intro a ha b hb ne
    exact (pair ha hb ne).mono sdiff_subset sdiff_subset
  have t : k ≤ (Sᶜ).card := calc
    k = ∑ _a ∈ M, 1 := by simp [count]
    _ ≤ ∑ a ∈ M, (a \ S).card := by
      refine sum_le_sum fun a ha => card_pos.mpr (sdiff_nonempty.mpr fun incl => ?_)
      obtain ⟨m, off⟩ := mem_sdiff.mp (inc ha)
      exact off (mem_powersetCard.mpr ⟨incl, in_layer.mp m⟩)
    _ = (M.biUnion fun a => a \ S).card := (card_biUnion dis).symm
    _ ≤ (Sᶜ).card := by
      apply card_le_card
      intro x hx
      obtain ⟨a, _, m⟩ := mem_biUnion.mp hx
      exact mem_compl.mpr (mem_sdiff.mp m).2
  rw [card_compl, Fintype.card_fin, sz] at t
  omega

private lemma rank_one (n k : ℕ) : f n 1 k ≤ k-1 := by
  apply upper_f
  intro F u free
  by_contra! h
  obtain ⟨M, sub, count⟩ := exists_subset_card_eq (show k ≤ F.card by omega)
  apply free
  refine ⟨M, sub, count, ?_⟩
  intro a ha b hb ne
  obtain ⟨x, rfl⟩ := card_eq_one.mp (u a (sub ha))
  obtain ⟨y, rfl⟩ := card_eq_one.mp (u b (sub hb))
  simpa using ne

end Twin
open Twin
variable {n r k : ℕ}

/-- On fewer than kr points the whole layer is feasible, unconditionally. -/
theorem f_of_lt_kr (h : n < k*r) : f n r k = n.choose r := by
  refine le_antisymm (upper_f fun F u _ => ?_) (clique_le le_rfl h)
  rw [← layer_size]
  exact card_le_card fun _ m => in_layer.mpr (u _ m)

/-- Gate 0 bridge. The lower limit in EMCStatement includes n = kr−1. -/
theorem twinEndBridge (hk : 2 ≤ k) (hr : 1 ≤ r) (ls : LSStatement k r) :
    EMCStatement r k := by
  intro n hn
  rw [Nat.mul_comm] at hn
  have kn : k ≤ k*r := by simpa using Nat.mul_le_mul_left k hr
  by_cases short : n < k*r
  · have eq : k*r-1 = n := by omega
    rw [f_of_lt_kr short, emcBound, Nat.mul_comm r k, eq, max_eq_left (Nat.sub_le _ _)]
  have hs : n-k+1 = n-(k-1) := by omega
  rw [emcBound, Nat.mul_comm r k, hs]
  apply le_antisymm
  · cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero => exact (rank_one n k).trans (le_max_of_le_left (by simp))
      | succ d =>
        cases n with
        | zero => omega
        | succ n =>
          exact upper_f (upper hk rfl ls (by omega))
  · exact max_le (clique_le hn (by omega)) (star_le (by omega) (by omega))

/-- Rank one has no nonzero lower-layer star density. The cleared
inequality is automatic and the matching argument above is unconditional. -/
theorem emc_rank_one (hk : 2 ≤ k) : EMCStatement 1 k := by
  apply twinEndBridge hk le_rfl
  simp [LSStatement, Twin.star]

/-- The version with no lower bound on the ground-set size. -/
theorem twinEndAll (hk : 2 ≤ k) (hr : 1 ≤ r) (ls : LSStatement k r) (n : ℕ) :
    f n r k = if n < k*r then n.choose r else emcBound n r k := by
  split
  · exact f_of_lt_kr (by assumption)
  · exact twinEndBridge hk hr ls n (by rw [Nat.mul_comm]; omega)

end Erdos1020
#print axioms Erdos1020.f_of_lt_kr
#print axioms Erdos1020.twinEndBridge
#print axioms Erdos1020.emc_rank_one
#print axioms Erdos1020.twinEndAll
