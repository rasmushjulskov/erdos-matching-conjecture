import Erdos1020General.PairTight
import Erdos1020General.DyadTheorem

/-! A necessary and sufficient equality criterion, including the small population
case and the comparison of the two proposed sizes. -/

namespace Erdos1020.Rigidity
open Finset Twin
variable {n k r q : ℕ} {F : Family n}

theorem Clique.safe (h : Clique q r F) (short : q < k*r) :
    ¬ F.HasHypergraphMatching k := by
  obtain ⟨S,sz,g⟩ := h
  rintro ⟨M,sub,count,pair⟩
  have inside : M.biUnion id ⊆ S := by
    intro x hx
    obtain ⟨a,ha,m⟩ := mem_biUnion.mp hx
    exact ((g a).mp (sub ha)).1 m
  have u (a : Finset (Fin n)) (m : a ∈ M) : (id a).card = r :=
    ((g a).mp (sub m)).2
  have t := card_le_card inside
  have dis : (M : Set _).PairwiseDisjoint id := fun _ ha _ hb ne => pair ha hb ne
  rw [card_biUnion dis,sum_const_nat u,count,sz] at t
  exact short.not_ge t

theorem cover_safe (h : Covered k F) (hk : 1 ≤ k) :
    ¬ F.HasHypergraphMatching k := by
  obtain ⟨S,sz,meet⟩ := h
  rintro ⟨M,sub,count,pair⟩
  have dis : (M : Set _).PairwiseDisjoint (fun a => a ∩ S) :=
    fun _ ha _ hb ne => (pair ha hb ne).mono inter_subset_left inter_subset_left
  have t : k ≤ S.card := calc
    k = ∑ _a ∈ M, 1 := by simp [count]
    _ ≤ ∑ a ∈ M, (a ∩ S).card := by
      refine sum_le_sum fun a ha => card_pos.mpr ?_
      obtain ⟨i,hi,inside⟩ := not_disjoint_iff.mp (meet _ (sub ha))
      exact ⟨i,mem_inter.mpr ⟨hi,inside⟩⟩
    _ = (M.biUnion fun a => a ∩ S).card := (card_biUnion dis).symm
    _ ≤ S.card := by
      apply card_le_card
      intro i hi
      obtain ⟨a,_,m⟩ := mem_biUnion.mp hi
      exact (mem_inter.mp m).2
  omega

theorem star_safe (h : IsStar k r F) (hk : 1 ≤ k) :
    ¬ F.HasHypergraphMatching k := by
  obtain ⟨S,sz,h⟩ := h
  exact cover_safe ⟨S,sz,fun a ha => ((h a).mp ha).2⟩ hk

def Winners (k r : ℕ) (F : Family n) : Prop :=
  if n < k*r then F = layer n r
  else if k = 2 then
    if n = 2*r then Two.Transversal r F else IsStar 2 r F
  else
    (Clique (k*r-1) r F ∧ starSize k n r ≤ (k*r-1).choose r) ∨
    (IsStar k r F ∧ (k*r-1).choose r ≤ starSize k n r)

theorem characterization (p : Slice.AnalyticInput) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (u : ∀ X ∈ F, X.card = r) :
    (¬ F.HasHypergraphMatching k ∧ F.card = f n r k) ↔ Winners k r F := by
  unfold Winners
  by_cases small : n < k*r
  · rw [ite_eq_left small,p.sizes n r k hr hk,ite_eq_left small]
    constructor
    · rintro ⟨_,sz⟩
      exact eq_of_subset_of_card_le (fun _ hx => in_layer.mpr (u _ hx))
        (by rw [layer_size,sz])
    intro h
    have cl : Clique n r F := by
      refine ⟨univ,by simp,fun X => ?_⟩
      rw [h,in_layer]
      exact ⟨fun m => ⟨subset_univ _,m⟩,fun m => m.2⟩
    exact ⟨cl.safe small,cl.card⟩
  rw [ite_eq_right small]
  by_cases h : k = 2
  · subst k
    rw [ite_eq_left rfl]
    by_cases tight : n = 2*r
    · rw [ite_eq_left tight]
      exact Two.exact_pairs hr tight.symm u
    rw [ite_eq_right tight]
    have room : 2*r < n := by omega
    constructor
    · exact fun t => (Two.exact_star hr room u t.1).mp t.2
    exact fun s => ⟨star_safe s (by decide),(Two.exact_star hr room u (star_safe s (by decide))).mpr s⟩
  rw [ite_eq_right h]
  have pop : k*r ≤ n := by omega
  have bound : f n r k = max ((k*r-1).choose r) (starSize k n r) := by
    rw [p.sizes n r k hr hk,ite_eq_right small,emcBound,Nat.mul_comm r k,
      show n-k+1 = n-(k-1) by have := Nat.le_mul_of_pos_right k hr; omega]
    rfl
  constructor
  · rintro ⟨free,sz⟩
    rcases p.equality (by omega : 3 ≤ k) hr pop F u free sz with c|s
    · left
      exact ⟨c,(le_max_right _ _).trans_eq (bound.symm.trans (sz.symm.trans c.card))⟩
    right
    exact ⟨s,(le_max_left _ _).trans_eq (bound.symm.trans (sz.symm.trans s.card))⟩
  rintro (⟨c,le⟩|⟨s,le⟩)
  · have pos := Nat.mul_pos (by omega : 0 < k) hr
    exact ⟨c.safe (by omega),by rw [bound,max_eq_left le,c.card]⟩
  exact ⟨star_safe s (by omega),by rw [bound,max_eq_right le,s.card]⟩

theorem classified {w : Domains.Region → Dyad.Spot → ByteArray} (ok : Dyad.verify w = true)
    (hk : 2 ≤ k) (hr : 1 ≤ r) (u : ∀ X ∈ F, X.card = r) :
    (¬ F.HasHypergraphMatching k ∧ F.card = f n r k) ↔ Winners k r F :=
  characterization (Dyad.verify_passed ok).complete hk hr u

#print axioms Clique.safe
#print axioms cover_safe
#print axioms characterization
#print axioms classified
end Erdos1020.Rigidity
