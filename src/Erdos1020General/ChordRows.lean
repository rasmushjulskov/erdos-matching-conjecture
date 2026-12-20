import Erdos1020General.KneserStep
import Erdos1020General.ChordMass
import Mathlib.Data.Finset.Sort

/-! Ordered restrictions to the complement of a row. The original upper
restriction from SliceRows is shared with the conditional bounds. -/

namespace Erdos1020.Slice
open Finset Twin
variable {n q k r : ℕ} {G H : Family n} {X : Finset (Fin n)}

def restrict (e : Fin q ↪o Fin n) (F : Family n) : Family q :=
  univ.filter fun A => A.map e.toEmbedding ∈ F

lemma mem_restrict {e : Fin q ↪o Fin n} {A : Finset (Fin q)} :
    A ∈ restrict e G ↔ A.map e.toEmbedding ∈ G := by simp [restrict]

lemma restrict_card {e : Fin q ↪o Fin n}
    (im : univ.map e.toEmbedding = Xᶜ) (F : Family n) :
    (restrict e F).card = (F.filter (Disjoint X)).card := by
  rw [← card_image_of_injective (restrict e F) (map_injective e.toEmbedding)]
  congr 1
  ext Y
  rw [mem_image, mem_filter, ← subset_compl_iff_disjoint_left, ← im, subset_map_iff]
  constructor
  · rintro ⟨A,m,rfl⟩
    exact ⟨mem_restrict.mp m, A, subset_univ _,rfl⟩
  rintro ⟨m,A,_,rfl⟩
  exact ⟨A,mem_restrict.mpr m,rfl⟩

lemma restrict_pair (hk : 1 ≤ k) (hr : 1 ≤ r)
    (ug : ∀ a ∈ G, a.card = r) (sub : H ⊆ eligible (k+1) r G) (hx : X ∈ G)
    {e : Fin q ↪o Fin n} (im : univ.map e.toEmbedding = Xᶜ) :
    restrict e H ⊆ eligible k r (restrict e G) := by
  classical
  have off (A : Finset (Fin q)) : Disjoint X (A.map e.toEmbedding) := by
    rw [← subset_compl_iff_disjoint_left, ← im, map_subset_map]
    exact subset_univ _
  intro A h
  obtain ⟨m, ins, guard⟩ := mem_filter.mp (sub (mem_restrict.mp h))
  refine mem_filter.mpr ⟨in_layer.mpr ?_, ?_, ?_⟩
  · simpa using in_layer.mp m
  · intro x out
    rw [mem_restrict, map_insert]
    exact ins _ (by rwa [mem_map'])
  rintro ⟨P,inc,sz,ds⟩
  apply guard
  rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel hk]
  apply Rigidity.matching_insert (mem_filter.mpr ⟨hx,off A⟩) (card_pos.mp (by rw [ug _ hx]; omega))
  refine ⟨P.image (map e.toEmbedding), ?_,
    by rw [card_image_of_injective _ (map_injective _), sz], ?_⟩
  · intro Y hy
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨g,d⟩ := mem_filter.mp (inc hb)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_restrict.mp g, (disjoint_map _).mpr d⟩, (off B).symm⟩
  intro a ha b hb ne
  obtain ⟨C,c,rfl⟩ := mem_image.mp ha
  obtain ⟨D,d,rfl⟩ := mem_image.mp hb
  exact (disjoint_map _).mpr (ds c d fun h => ne (congrArg _ h))

lemma restrict_shifted (e : Fin q ↪o Fin n) (sh : IsLeftShifted G) :
    IsLeftShifted (restrict e G) := by
  intro i j lt a m hj hi
  rw [mem_restrict, map_insert, map_erase]
  exact sh _ _ (e.strictMono lt) _ (mem_restrict.mp m)
    ((mem_map' e.toEmbedding).mpr hj) (fun h => hi ((mem_map' e.toEmbedding).mp h))

lemma restrict_uniform (e : Fin q ↪o Fin n) (ug : ∀ a ∈ G, a.card = r) :
    ∀ a ∈ restrict e G, a.card = r := fun _ h => by simpa using ug _ (mem_restrict.mp h)

lemma restrict_free {e : Fin q ↪o Fin n} (im : univ.map e.toEmbedding = Xᶜ)
    (free : ¬ (G.filter fun b => Disjoint b X).HasHypergraphMatching k) :
    ¬ (restrict e G).HasHypergraphMatching k := by
  rintro ⟨M,sub,num,ds⟩
  apply free
  refine ⟨M.image (map e.toEmbedding), ?_, by rw [card_image_of_injective _ (map_injective _),num],
    ?_⟩
  · intro Y hy
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_restrict.mp (sub ha), ?_⟩
    rw [disjoint_comm, ← subset_compl_iff_disjoint_left, ← im, map_subset_map]
    exact subset_univ _
  intro A hA B hB ne
  obtain ⟨C,c,rfl⟩ := mem_image.mp hA
  obtain ⟨D,d,rfl⟩ := mem_image.mp hB
  exact (disjoint_map _).mpr (ds c d fun h => ne (congrArg _ h))

/-- Denominator-cleared G-side row inequality. Here k is the smaller matching size. -/
theorem row_bound (hk : 2 ≤ k) (hr : 1 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (sh : IsLeftShifted G) (ug : ∀ a ∈ G, a.card = r)
    (sub : H ⊆ eligible (k+1) r G) (hx : X ∈ G) :
    let q := k*r-1
    (G.filter (Disjoint X)).card * star q (k-1) (r-1) +
      (H.filter (Disjoint X)).card * (q-(k-1)).choose r ≤ q.choose r * star q (k-1) (r-1) := by
  have sz : Xᶜ.card = k*r-1 := by
    rw [card_compl, Fintype.card_fin, ug _ hx, pop, Nat.succ_mul]; omega
  let e := Xᶜ.orderEmbOfFin sz
  have im : univ.map e.toEmbedding = Xᶜ := map_orderEmbOfFin_univ _ _
  have sg := restrict_shifted e sh
  have u := restrict_uniform e ug
  dsimp only
  rw [← restrict_card im, ← restrict_card im]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card
    (restrict_pair (by omega) hr ug sub hx im))) _).trans (ls _ sg u)

theorem row_lower (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (sh : IsLeftShifted G) (ug : ∀ a ∈ G, a.card = r)
    (sub : H ⊆ eligible (k+1) r G) (hx : X ∈ G) :
    (H.filter (Disjoint X)).card ≤ star (k*r-1) (k-1) (r-1) := by
  have sz : Xᶜ.card = k*r-1 := by
    rw [card_compl, Fintype.card_fin, ug _ hx, pop, Nat.succ_mul]
    omega
  let e := Xᶜ.orderEmbOfFin sz
  have im : univ.map e.toEmbedding = Xᶜ := map_orderEmbOfFin_univ _ _
  rw [← restrict_card im]
  exact ChordCut.lower_bound hk hr rfl ls (restrict_shifted e sh) (restrict_uniform e ug)
    (restrict_pair (by omega) (by omega) ug sub hx im)

#print axioms row_bound
#print axioms row_lower
#print axioms restrict_free
end Erdos1020.Slice
