import Erdos1020General.PairLayers

/-! Equality in the intersecting-family bound away from the complementary pairs. -/
namespace Erdos1020.Rigidity.Two
open Finset Twin
open scoped FinsetFamily
variable {n r : ℕ} {F : Family n} {G : Family (n+1)}

theorem link_cover (hr : 1 ≤ r) (pop : 2*(r+1) ≤ n)
    (sh : IsLeftShifted G) (u : ∀ X ∈ G, X.card = r+1)
    (free : ¬ G.HasHypergraphMatching 2) (link : IsStar 2 r (part G true)) :
    Covered 2 G := by
  obtain ⟨C,c,all⟩ := link
  refine ⟨C.map Fin.castSuccEmb,by rw [card_map,c],?_⟩
  intro X hx off
  obtain ⟨b,Y,rfl⟩ := to_sections X
  have dis : Disjoint Y C := by
    apply disjoint_left.mpr
    intro i hi ic
    exact disjoint_left.mp off (old.mpr hi) (mem_map.mpr ⟨i,ic,rfl⟩)
  have hy := mem_part.mpr hx
  cases b with
  | true => exact ((all _).mp hy).2 dis
  | false =>
    have room : r ≤ Yᶜ.card := by
      rw [card_compl,Fintype.card_fin,delete_uniform u _ hy]
      omega
    obtain ⟨Z,hC,hZ,sz⟩ := exists_subsuperset_card_eq
      (subset_compl_iff_disjoint_left.mpr dis) (show C.card ≤ r by omega) room
    have meet : ¬ Disjoint Z C := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
      exact fun h => disjoint_left.mp h (hC hi) hi
    exact cross sh u free _ hy _ ((all _).mpr ⟨sz,meet⟩)
      (subset_compl_iff_disjoint_left.mp hZ)

theorem shift_unique (hr : 1 ≤ r) (room : 2*r < n)
    (shifted : ∀ G : Family n, IsLeftShifted G → (∀ X ∈ G, X.card = r) →
      ¬ G.HasHypergraphMatching 2 → starSize 2 n r ≤ G.card → IsStar 2 r G) :
    StarUnique 2 n r := by
  intro F u free big
  by_contra bad
  let P (G : Family n) :=
    (∀ X ∈ G, X.card = r) ∧ ¬ G.HasHypergraphMatching 2 ∧ ¬ IsStar 2 r G
  have stable : ∀ W, P W → ∀ i j : Fin n, i < j → ∀ a ∈ W, j ∈ a → i ∉ a →
      insert i (a.erase j) ∉ W → P (𝓒 {i} {j} W) := by
    rintro W ⟨v,safe,fail⟩ i j lt a ha hj hi out
    have sized : (W : Set (Finset (Fin n))).Sized r := fun _ h => v _ h
    refine ⟨fun _ h => sized.uvCompression (by simp) h,compress_free i j safe,?_⟩
    exact fun g => fail (reverse_star (by decide) hr room.le (by omega) v safe ha hj hi out g)
  obtain ⟨G,sz,v,safe,sh,_,_,fail⟩ := shift_free_with P stable F u free ⟨u,free,bad⟩
  exact fail (shifted G sh v safe (sz.symm ▸ big))

theorem star_unique (hr : 1 ≤ r) (room : 2*r < n) : StarUnique 2 n r := by
  induction r,hr using Nat.le_induction generalizing n with
  | base =>
    intro F u free big
    apply Covered.full _ u big
    rw [size (by decide) room.le] at big
    obtain ⟨X,hx⟩ := card_pos.mp (show 0 < F.card by simpa using big)
    exact ⟨X,u _ hx,fun Y hy => inter (by decide) u free _ hy _ hx⟩
  | succ r hr ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have pop : 2*(r+1) ≤ n := by omega
    apply shift_unique (by omega) room
    intro G sh u free big
    have h := ih (n := n) (by omega) (part G true) (link_uniform u)
      (link_inter (by omega) sh u free).safe (link_large hr pop u free big)
    exact (link_cover hr pop sh u free h).full u big

theorem exact_star (hr : 1 ≤ r) (room : 2*r < n)
    (u : ∀ X ∈ F, X.card = r) (free : ¬ F.HasHypergraphMatching 2) :
    F.card = f n r 2 ↔ IsStar 2 r F := by
  rw [bound hr room.le]
  exact ⟨fun h => star_unique hr room F u free h.ge,fun h => h.card⟩

#print axioms link_cover
#print axioms shift_unique
#print axioms star_unique
#print axioms exact_star
end Erdos1020.Rigidity.Two
