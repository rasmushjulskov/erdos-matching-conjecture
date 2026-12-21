import Erdos1020General.DyadStatement
import Erdos1020General.PairAll
import Erdos1020General.SectionReviewed
import Erdos1020General.SectionInfinity

/-! Reader-facing corollaries for the paper. These use the public theorem
interfaces. The numerical verifier does not import this module. -/

namespace Erdos1020.Paper
open Finset Twin
variable {n k r : ℕ} {G H : Family n} {w : Domains.Region → Dyad.Spot → ByteArray}

/-- The family version of the matching bound. -/
theorem matching_bound (ok : Dyad.verify w = true) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (pop : k*r ≤ n) (u : ∀ X ∈ G, X.card = r) (free : ¬ G.HasHypergraphMatching k) :
    G.card ≤ max ((k*r-1).choose r) (n.choose r - (n-k+1).choose r) := by
  have bound : G.card ≤ f n r k := by
    let : DecidablePred (fun F : Family n => ¬ F.HasHypergraphMatching k) :=
      fun _ => Classical.propDecidable _
    unfold f Hypergraph.extremalNumber
    apply le_sup
    rw [mem_filter, mem_powerset]
    exact ⟨fun _ h => in_layer.mpr (u _ h), free⟩
  rw [Dyad.sizes ok n r k hr hk, ite_eq_right (not_lt.mpr pop), emcBound, Nat.mul_comm r] at bound
  exact bound

/-- Count form of the two-layer inequality. Membership in eligible includes
the rank, insertion and forbidden partition tests for each lower row. -/
theorem two_layers (ok : Dyad.verify w = true) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = k*r-1) (sh : IsLeftShifted G) (u : ∀ X ∈ G, X.card = r)
    (sub : H ⊆ eligible k r G) :
    G.card * star n (k-1) (r-1) + H.card * (n-(k-1)).choose r ≤
      n.choose r * star n (k-1) (r-1) := by
  subst n
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sub)) _).trans
    ((Dyad.verify_passed ok).complete.chord k r hk hr G sh u)

/-- At the star endpoint, a shifted layer meets the initial block of k-1 points. -/
private theorem initial_star (hk : 2 ≤ k) (hr : 1 ≤ r) (room : r ≤ n-(k-1))
    (sh : IsLeftShifted G) (u : ∀ X ∈ G, X.card = r) (st : IsStar k r G) :
    ∀ X, X ∈ G ↔ X.card = r ∧ ∃ i ∈ X, i.val < k-1 := by
  let j : Fin n := ⟨k-1, by omega⟩
  let T := Iio j
  have ht : T.card = k-1 := Fin.card_Iio j
  let A := (layer n r).filter (fun X => ¬ Disjoint X T)
  have a : ∀ X, X ∈ A ↔ X.card = r ∧ ¬ Disjoint X T :=
    fun X => by simp [A]
  have sub : G ⊆ A := by
    intro X hx
    refine (a X).mpr ⟨u X hx, fun off => ?_⟩
    apply Slice.shifted_star room hr sh st
    exact ⟨X,hx,fun i hi => le_of_not_gt fun h =>
      disjoint_left.mp off hi (mem_Iio.mpr (show i < j from h))⟩
  have sa : IsStar k r A := ⟨T,ht,a⟩
  have eq := eq_of_subset_of_card_le sub (by rw [sa.card,st.card])
  intro X
  rw [eq, a, not_disjoint_iff]
  simp [T, j, Fin.lt_def]

/-- At equality both shifted layers are determined, including the graph case. -/
theorem two_layers_equal (ok : Dyad.verify w = true) (hk : 3 ≤ k) (hr : 2 ≤ r)
    (pop : n = k*r-1) (sh : IsLeftShifted G) (u : ∀ X ∈ G, X.card = r)
    (sl : IsLeftShifted H) (sub : H ⊆ eligible k r G)
    (line : G.card * star n (k-1) (r-1) + H.card * (n-(k-1)).choose r =
      n.choose r * star n (k-1) (r-1)) :
    (G = layer n r ∧ H = ∅) ∨
    ((∀ X, X ∈ G ↔ X.card = r ∧ ∃ i ∈ X, i.val < k-1) ∧
     (∀ Y, Y ∈ H ↔ Y.card = r-1 ∧ ∃ i ∈ Y, i.val < k-1)) := by
  classical
  have hk' : 2 ≤ k := by omega
  have room := ChordCut.room hk' hr pop
  have pos := Nat.choose_pos room
  have rigid : Rigidity.TightChord k r n := by
    rcases hr.eq_or_lt with h | h
    · subst r
      exact Rigidity.graph_tight hk' pop
    rw [pop]
    exact (Dyad.verify_passed ok).complete.sharp k r hk h
  rcases rigid G H sh u sl sub line with full | st
  · left
    refine ⟨full, card_eq_zero.mp ?_⟩
    rw [full,layer_size] at line
    have zero : H.card * (n-(k-1)).choose r = 0 := by omega
    exact (Nat.mul_eq_zero.mp zero).resolve_right pos.ne'
  right
  refine ⟨initial_star hk' (by omega) room sh u st, ?_⟩
  have lower : H.card = starSize k n (r-1) := by
    rw [st.card, starSize] at line
    apply Nat.eq_of_mul_eq_mul_right pos
    unfold starSize
    have e := congrArg (fun x => x * star n (k-1) (r-1)) (star_split n (k-1) r)
    exact Nat.add_left_cancel (line.trans (by simpa only [add_mul, mul_comm] using e.symm))
  have v : ∀ Y ∈ H, Y.card = r-1 := fun _ h => in_layer.mp (mem_filter.mp (sub h)).1
  have cover : Covered k H := by
    obtain ⟨T,ht,members⟩ := st
    refine ⟨T,ht,?_⟩
    intro Y hy off
    have lt : Y.card < Tᶜ.card := by
      rw [v Y hy, card_compl, Fintype.card_fin, ht]
      omega
    obtain ⟨i,hi,miss⟩ := exists_mem_notMem_of_card_lt_card lt
    have gi := (mem_filter.mp (sub hy)).2.1 i miss
    exact ((members _).mp gi).2 (disjoint_insert_left.mpr ⟨mem_compl.mp hi,off⟩)
  exact initial_star hk' (by omega) (by omega) sl v (cover.full v lower.ge)

/-- Propagation for a real fraction. The integer chord is applied at the
actual ratio of the two cardinalities, without rounding the hypothesis. -/
theorem propagate {m d : ℕ} {p : ℝ} (room : d+1 ≤ n-m)
    (hp : 0 ≤ p) (hu : p ≤ 1) (u : ∀ X ∈ G, X.card = d+1)
    (v : ∀ Y ∈ H, Y.card = d) (ins : Completes G H)
    (small : (G.card : ℝ) ≤ p * star n m (d+1)) :
    (H.card : ℝ) ≤ p * star n m d := by
  have bound : G.card ≤ star n m (d+1) := by
    exact_mod_cast small.trans (mul_le_of_le_one_left (by positivity) hu)
  by_cases zero : star n m (d+1) = 0
  · have empty : G = ∅ := card_eq_zero.mp (by omega)
    have h : H = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro Y hy
      obtain ⟨i,_,off⟩ := exists_mem_notMem_of_card_lt_card
        (show Y.card < (univ : Finset (Fin n)).card by
          rw [v Y hy, card_univ, Fintype.card_fin]; omega)
      exact (notMem_empty _ (empty ▸ ins Y hy i off))
    rw [h,card_empty,Nat.cast_zero]
    positivity
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp [Twin.star] at zero)
  have size := Nat.sub_add_cancel bound
  have pos := Nat.pos_of_ne_zero zero
  have a := link_chord (c := star n m (d+1) - G.card) (p := G.card) room hm
    (by rwa [size]) u v ins (by rw [size, mul_comm])
  rw [size] at a
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < star n m (d+1) by exact_mod_cast pos)
  calc
    _ ≤ (G.card:ℝ) * star n m d := by exact_mod_cast a
    _ ≤ (p * star n m (d+1)) * star n m d := mul_le_mul_of_nonneg_right small (by positivity)
    _ = _ := by ring

open EMC Slice Slice.Traces Slice.Ordered.Sections

/-- The non-star case of the exterior lemma. The four-row exception
is handled elsewhere, so this statement starts at five rows. -/
theorem gap {m : ℕ} {W : Row n → ℝ} (hm : 4 ≤ m) (hr : 3 ≤ r)
    (pop : n = (m+1)*r-1) (pair : OnLine (m+1) r G W) (miss : mean r (ind G) < 1)
    (other : ¬ IsStar (m+1) r G) (s : Smaller (m+1) r) :
    1/(2*((m:ℝ)+1)) < exteriorAverage (m+1) r G W ∧
    1/25 < mass m r G W (ext n (m+1)) ∧
    (5 ≤ r → 1/20 < mass m r G W (ext n (m+1))) := by
  have room := ChordCut.room (by omega : 2 ≤ m+1) (by omega : 2 ≤ r) pop
  have outside : Exterior (m+1) G :=
    exterior_of_uncovered (by omega) (fun c =>
      other (c.full pair.uniform (pair.at_star (by omega) (by omega) pop)))
  obtain ⟨pi, w⟩ := exterior_floors (by omega : 3 ≤ m) hr pop ⟨pair,miss,outside⟩ s
  rw [piFloor,ite_eq_right (by omega : m ≠ 3)] at pi
  rw [wFloor,ite_eq_right (by omega : m ≠ 3)] at w
  refine ⟨by push_cast at pi; exact pi,?_,?_⟩
  · split at w <;> norm_num at w ⊢ <;> linarith only [w]
  · intro h
    rw [ite_eq_right (by omega : ¬ r-1 < 4)] at w
    push_cast at w
    exact w

/-- The far-region appendix uses only the preceding matching-size premise. -/
theorem far_short {m : ℕ} {W : Row n → ℝ} (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (band : Reviewed m r ∨ 16 ≤ m) (ls : LSStatement m r)
    (pair : OnLine (m+1) r G W) (miss : mean r (ind G) < 1) :
    excess r G W < eMin (m+1) r + 3/10 := by
  have hm : 3 ≤ m := by unfold Reviewed at band; omega
  have hi : excess r G W < 1 := by
    rw [pair.densities.1,upWeight] at miss
    exact lt_of_mul_lt_mul_left
      (by linarith only [miss] : lowWeight (m+1) r * excess r G W < lowWeight (m+1) r * 1)
      (low_pos (by omega) (by omega)).le
  apply lt_of_not_ge
  intro lo
  apply far (initial (by omega) hr pop) hm ls pair lo hi
  rw [pop]
  exact band.elim (reviewed m r hr) (fun big => large_finish big hr)

#print axioms matching_bound
#print axioms two_layers
#print axioms two_layers_equal
#print axioms propagate
#print axioms gap
#print axioms far_short
end Erdos1020.Paper
