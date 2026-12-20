import Erdos1020General.ThreePatterns

/-! A missing upper row containing w forces the entire suffix at w
to be missing. If the upper family is nonfull it thus consists of every
row meeting an initial segment. -/

namespace Erdos1020.ThreePatterns
open Finset Twin
variable {n d : ℕ} {G H : Family n} {w : Fin n} {A X Y : Finset (Fin n)}

lemma move_missing (sh : IsLeftShifted G) (one : SingleExchange d G)
    (cx : X.card = d+1) (mx : X ∉ G) (wx : w ∈ X)
    {v : Fin n} (lt : w < v) (off : v ∉ X) {i : Fin n} (hi : i ∈ X) :
    insert v (X.erase i) ∉ G := by
  intro m
  have yes := (one X cx mx v off i hi w wx).mp m
  have old := prefer sh lt (notMem_erase _ _) (fun h => off (mem_of_mem_erase h)) yes
  exact mx (by rwa [insert_erase wx] at old)

theorem suffix (sh : IsLeftShifted G) (one : SingleExchange d G)
    (ca : A.card = d+1) (ma : A ∉ G) (wa : w ∈ A)
    (cy : Y.card = d+1) (sy : ∀ i ∈ Y, w ≤ i) : Y ∉ G := by
  intro my
  let L := (layer n (d+1)).filter fun U => w ∈ U ∧ U ∉ G
  obtain ⟨X,hx,best⟩ := L.exists_min_image (fun x => (x \ Y).card)
    ⟨A,mem_filter.mpr ⟨in_layer.mpr ca,wa,ma⟩⟩
  obtain ⟨sz,wx,mx⟩ := mem_filter.mp hx
  have cx := in_layer.mp sz
  have ne : Y ≠ X := fun e => mx (e ▸ my)
  obtain ⟨v,vy,vx⟩ := not_subset.mp (show ¬ Y ⊆ X from
    fun h => ne (eq_of_subset_of_card_le h (by omega)))
  have lt : w < v := (sy v vy).lt_of_ne (fun h => vx (h ▸ wx))
  have miss {i : Fin n} (ix : i ∈ X) := move_missing sh one cx mx wx lt vx ix
  have count {i : Fin n} (hi : i ∈ X) : (insert v (X.erase i)).card = d+1 := by
    rw [card_insert_of_notMem (fun m => vx (mem_of_mem_erase m)),card_erase_add_one hi,cx]
  by_cases sub : X.erase w ⊆ Y
  · have eq := eq_of_subset_of_card_le (insert_subset vy sub) (by rw [cy,count wx])
    exact miss wx (by rwa [eq])
  obtain ⟨i,hi,iy⟩ := not_subset.mp sub
  obtain ⟨iw,ix⟩ := mem_erase.mp hi
  let Z := insert v (X.erase i)
  have wz : w ∈ Z := mem_insert_of_mem (mem_erase.mpr ⟨iw.symm,wx⟩)
  have dec : Z \ Y ⊆ (X \ Y).erase i := by
    intro z hz
    obtain ⟨inZ,out⟩ := mem_sdiff.mp hz
    obtain ⟨zi,zx⟩ := mem_erase.mp ((mem_insert.mp inZ).resolve_left (fun e => out (e ▸ vy)))
    exact mem_erase.mpr ⟨zi,mem_sdiff.mpr ⟨zx,out⟩⟩
  have h := best Z (mem_filter.mpr ⟨in_layer.mpr (count ix),wz,miss ix⟩)
  exact (card_erase_lt_of_mem (mem_sdiff.mpr ⟨ix,iy⟩)).not_ge (h.trans (card_le_card dec))

/-- If there is no two-point cover, then every row using any of
the first three points must be present. -/
theorem first_three (pop : 3 ≤ n) (sh : IsLeftShifted G)
    (ug : ∀ X ∈ G, X.card = d+1) (one : SingleExchange d G) (un : ¬ Covered 3 G)
    (lt : w.val ≤ 2) (cx : X.card = d+1) (wx : w ∈ X) : X ∈ G := by
  by_contra miss
  obtain ⟨T,sub,ct⟩ := exists_superset_card_eq
    (show (Iio w).card ≤ 2 by rw [Fin.card_Iio]; exact lt)
    (show 2 ≤ Fintype.card (Fin n) by simpa using show 2 ≤ n by omega)
  apply un
  refine ⟨T,ct,?_⟩
  intro Y hy off
  apply suffix sh one cx miss wx (ug _ hy) _ hy
  intro i hi
  exact le_of_not_gt (fun e => disjoint_left.mp off hi (sub (mem_Iio.mpr e)))

#print axioms suffix
#print axioms first_three
end Erdos1020.ThreePatterns
