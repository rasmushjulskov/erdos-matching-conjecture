import Erdos1020General.SectionSplit
import Erdos1020General.ChordOutside

/-! On deleting a supported lower row, keep the full link of the
largest remaining label. The matching test uses the original lower
row, while the insertion test follows by shifting. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n q k r : ℕ} {a : Fin n} {Y Z : Row n} {G : Family n} {H : Row n → ℝ}

def link (a : Fin n) (G : Family n) : Family n :=
  univ.filter fun Z => a ∉ Z ∧ insert a Z ∈ G

theorem mem_link : Z ∈ link a G ↔ a ∉ Z ∧ insert a Z ∈ G := by simp [link]

theorem uniform_link (ug : ∀ X ∈ G, X.card = r) :
    ∀ Z ∈ link a G, Z.card = r-1 := by
  intro Z hz
  obtain ⟨off,hg⟩ := mem_link.mp hz
  rw [← ug _ hg,card_insert_of_notMem off,Nat.add_sub_cancel]

theorem restrict_link (hk : 1 ≤ k) (p : Pair (k+1) r G H) (hy : 0 < H Y)
    (out : a ∉ Y) (last : ∀ i ∉ insert a Y, i < a) {e : Fin q ↪o Fin n}
    (im : univ.map e.toEmbedding = (insert a Y)ᶜ) :
    restrict e (link a G) ⊆ Twin.eligible k r (restrict e G) := by
  classical
  have off (A : Row q) : Disjoint (insert a Y) (A.map e.toEmbedding) := by
    rw [← subset_compl_iff_disjoint_left, ← im, map_subset_map]
    exact subset_univ _
  have none (A : Row q) := (disjoint_insert_left.mp (off A)).1
  intro A h
  have ha := mem_restrict.mp h
  have inG := (mem_link.mp ha).2
  obtain ⟨_,_,free⟩ := mem_filter.mp (p.support Y hy)
  refine mem_filter.mpr ⟨Twin.in_layer.mpr ?_, ?_, ?_⟩
  · simpa using uniform_link p.uniform _ ha
  · intro j no
    have le : e j < a := last _ fun h =>
      disjoint_left.mp (off {j}) h ((mem_map' e.toEmbedding).mpr (mem_singleton_self j))
    have no' : e j ∉ A.map e.toEmbedding := fun h => no ((mem_map' e.toEmbedding).mp h)
    rw [mem_restrict,map_insert]
    have s := p.shifted _ _ le _ inG (mem_insert_self _ _) (by simp [le.ne,no'])
    rwa [erase_insert (none A)] at s
  rintro ⟨M,inc,sz,ds⟩
  apply free
  rw [Nat.add_sub_cancel,← Nat.sub_add_cancel hk]
  have dis : Disjoint (insert a (A.map e.toEmbedding)) Y :=
    disjoint_insert_left.mpr ⟨out,(disjoint_insert_left.mp (off A)).2.symm⟩
  apply Rigidity.matching_insert (mem_filter.mpr ⟨inG,dis⟩) (insert_nonempty _ _)
  refine ⟨M.image (map e.toEmbedding), ?_,
    by rw [card_image_of_injective _ (map_injective _),sz], ?_⟩
  · intro W hw
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hw
    obtain ⟨g,d⟩ := mem_filter.mp (inc hb)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_restrict.mp g,
      (disjoint_insert_left.mp (off B)).2.symm⟩,
      disjoint_insert_right.mpr ⟨none B,(disjoint_map _).mpr d⟩⟩
  intro x hx y hy ne
  obtain ⟨C,c,rfl⟩ := mem_image.mp hx
  obtain ⟨D,d,rfl⟩ := mem_image.mp hy
  exact (disjoint_map _).mpr (ds c d fun h => ne (congrArg _ h))

theorem full_link (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) (hy : 0 < H Y)
    (out : a ∉ Y) (last : ∀ i ∉ insert a Y, i < a) :
    Score k r (K r univ (ind G) (insert a Y))
      (K (r-1) univ (part a (ind G)) (insert a Y)) ≤ upWeight k r := by
  have sz : (insert a Y)ᶜ.card = k*r-1 := by
    rw [card_compl,Fintype.card_fin,p.uniform _ (p.insert hy out),(off_size hk hr pop).1]
  let e := (insert a Y)ᶜ.orderEmbOfFin sz
  have im : univ.map e.toEmbedding = (insert a Y)ᶜ := map_orderEmbOfFin_univ _ _
  have sub := restrict_link (by omega : 1 ≤ k) p hy out last im
  have eq : K (r-1) univ (part a (ind G)) (insert a Y) =
      K (r-1) univ (ind (link a G)) (insert a Y) := by
    refine avg_congr fun X hx => ?_
    have no : a ∉ X := fun ha => (mem_sdiff.mp ((mem_powersetCard.mp hx).1 ha)).2
      (mem_insert_self _ _)
    simp [part,ind,mem_link,no]
  rw [eq,← density_restrict im p.uniform,← density_restrict im (uniform_link p.uniform)]
  apply comparison hk hr
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sub)) _)
    (ls _ (restrict_shifted e p.shifted) (restrict_uniform e p.uniform))

def delta (a : Fin n) (G : Family n) (H : Row n → ℝ) (Z : Row n) :=
  part a (ind G) Z - H Z

theorem K_erase (a : Fin n) (Y : Row n) (t : ℕ) (f : Row n → ℝ) :
    K t univ f (insert a Y) = K t (univ.erase a) f Y := by
  have e : (univ : Row n) \ insert a Y = univ.erase a \ Y := by
    ext x
    simp
  rw [K,e,K]

theorem retained (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) (hy : 0 < H Y)
    (out : a ∉ Y) (last : ∀ i ∉ insert a Y, i < a) :
    lowWeight k r / (rate n r * lowWeight (k+1) r) *
        K (r-1) (univ.erase a) (delta a G H) Y ≤
      slack k r G H (insert a Y) := by
  have size : r ≤ (insert a Y)ᶜ.card := by
    rw [card_compl,Fintype.card_fin,p.uniform _ (p.insert hy out),(off_size hk hr pop).1]
    exact (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  have h := full_link hk hr pop ls p hy out last
  have pos := mul_pos (rate_pos hr (off_size hk hr pop).2.1) (low_pos (by omega : 2 ≤ k+1) hr)
  rw [slack,K_test size,← K_erase,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ pos.le
  unfold Score K at h ⊢
  unfold delta
  rw [avg_sub]
  linarith only [h]

#print axioms full_link
#print axioms retained

#print axioms restrict_link
end Erdos1020.Slice.Ordered.Sections
