import Erdos1020General.K3Triples
import Erdos1020General.ChordObstruction

/-! The integral equation forces thirteen lower pairs. An exterior
triple forces at most eleven, by three short shifted cases. -/

namespace Erdos1020.Triples
open Finset Twin

variable {G H : Family 8}

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem first_outside (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = 3)
    (out : Slice.Exterior 3 G) : row (2,3,4) ∈ G := by
  obtain ⟨X,hx,h⟩ := out
  have mem : X ∈ (Ici (2 : V)).powersetCard 3 :=
    mem_powersetCard.mpr ⟨fun i hi => mem_Ici.mpr (h _ hi),ug _ hx⟩
  have test : ∀ Y ∈ (Ici (2 : V)).powersetCard 3, ∃ t ∈ triples,
      row t = Y ∧ (t.1 < t.2.1 ∧ t.2.1 < t.2.2) ∧ (2,3,4) ≤ t := by
    decide +kernel
  obtain ⟨t,_,rfl,u,v⟩ := test X mem
  exact lower_triple sh (by decide) u v hx

theorem fewer (sh : IsLeftShifted G) (sl : IsLeftShifted H)
    (sub : H ⊆ eligible 3 3 G) (outside : row (2,3,4) ∈ G) :
    H.card ≤ 11 := by
  classical
  have cp := cap_pairs sl (fun _ m => in_layer.mp (mem_filter.mp (sub m)).1)
  have noPair (a : Pair) {X Z : Finset V} (mx : X ∈ G) (mz : Z ∈ G)
      (test : X ≠ Z ∧ Disjoint X Z ∧ Disjoint X (edge a) ∧ Disjoint Z (edge a)) :
      edge a ∉ H := by
    intro m
    obtain ⟨ne,d,dx,dz⟩ := test
    exact (mem_filter.mp (sub m)).2.2 (outside_pair mx mz ne d dx dz)
  by_cases a : row (2,4,7) ∈ G
  · have m : row (1,3,6) ∈ G :=
      lower_triple sh (by decide) (by decide) (by decide) a
    have e := noPair (0,5) m a (by decide +kernel)
    exact (cp 10 [(0,5)] (by simp [e]) (by decide) (by decide +kernel)).trans (by decide)
  by_cases b : row (1,5,7) ∈ G
  · have m : row (0,4,6) ∈ G :=
      lower_triple sh (by decide) (by decide) (by decide) b
    have e := noPair (0,6) b outside (by decide +kernel)
    have f := noPair (2,3) m b (by decide +kernel)
    exact (cp 9 [(0,6),(2,3)] (by simp [e,f]) (by decide) (by decide +kernel)).trans
      (by decide)
  have incomplete (x : Pair) {X : Finset V} (h : X ∉ G)
      (e : 7 ∉ edge x ∧ insert 7 (edge x) = X) : edge x ∉ H :=
    fun m => h (e.2 ▸ (mem_filter.mp (sub m)).2.1 7 e.1)
  have e := incomplete (1,5) b (by decide +kernel)
  have f := incomplete (2,4) a (by decide +kernel)
  exact cp 11 [(1,5),(2,4)] (by simp [e,f]) (by decide) (by decide +kernel)

theorem tight33 : Rigidity.TightChord 3 3 8 := by
  intro G H sh u sl sub h
  change G.card * 13 + H.card * 20 = 56 * 13 at h
  have le : G ⊆ layer 8 3 := fun _ hx => in_layer.mpr (u _ hx)
  by_cases t : 56 ≤ G.card
  · left
    exact eq_of_subset_of_card_le le (by rw [layer_size]; exact t)
  right
  have ge : 36 ≤ G.card := by
    have p := Slice.OnLine.actual (by decide : 2 ≤ 3) (by decide : 2 ≤ 3)
      (by decide : 8 = 3*3-1) sh u sl sub h
    exact p.at_star (by decide) (by decide) rfl
  suffices Covered 3 G from this.full u ge
  by_contra un
  have e := Slice.exterior_of_uncovered (by decide : 3-1 < 8) un
  have small := fewer sh sl sub (first_outside sh u e)
  omega

theorem clear33 : Slice.Excludes 3 3 :=
  (Slice.excludes_iff (by decide) (by decide)).mpr
    ((Slice.local_equivalence (by decide) (by decide)).mpr ⟨ls_three_three,tight33⟩)

#print axioms first_outside
#print axioms fewer
#print axioms tight33
#print axioms clear33
end Erdos1020.Triples
