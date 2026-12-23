import Erdos1020General.K3Cones
import Erdos1020General.K3Chord

/-!
# LS(3,3) by nine cases

A pair is forbidden if it has an absent completion or leaves two
disjoint triples. At each leaf we count the upward closures of the
forbidden pairs and absent triples. No search program enters the proof.
-/

namespace Erdos1020
open Finset Twin

namespace Triples
variable {G H : Family 8}

private lemma tiling (guard : ∀ Y ∈ H,
    ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    (a : Pair) {X Z : Finset V} (mx : X ∈ G) (mz : Z ∈ G)
    (test : X ≠ Z ∧ Disjoint X Z ∧ Disjoint X (edge a) ∧ Disjoint Z (edge a)) :
    edge a ∉ H := by
  intro m
  obtain ⟨ne, d, dx, dz⟩ := test
  exact guard _ m (outside_pair mx mz ne d dx dz)

private lemma incomplete (ins : Completes G H) (a : Pair) (x : V)
    {X : Finset V} (out : X ∉ G) (test : x ∉ edge a ∧ insert x (edge a) = X) :
    edge a ∉ H := by
  intro m
  exact out (test.2 ▸ ins _ m x test.1)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem score (sh : IsLeftShifted G) (shift : IsLeftShifted H)
    (ug : ∀ X ∈ G, X.card = 3) (uh : ∀ Y ∈ H, Y.card = 2)
    (ins : Completes G H)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    (above : 37 ≤ G.card) (active : 7 ≤ H.card) :
    G.card * 13 + H.card * 20 ≤ 56 * 13 := by
  have ct := cap_triples sh ug
  have cp := cap_pairs shift uh
  by_cases a : row (2,4,7) ∈ G
  · have m : row (1,3,6) ∈ G :=
      lower_triple sh (by decide) (by decide) (by decide) a
    have e := tiling guard (0,5) m a (by decide +kernel)
    by_cases b : row (0,5,6) ∈ G
    · have f := tiling guard (1,3) b a (by decide +kernel)
      have := cp 5 [(0,5),(1,3)] (by simp [e,f]) (by decide) (by decide +kernel)
      omega
    have gx := ct 40 [(0,5,6)] (by simp [b]) (by decide) (by decide +kernel)
    have hy := cp 10 [(0,5)] (by simp [e]) (by decide) (by decide +kernel)
    omega
  have e24 := incomplete ins (2,4) 7 a (by decide +kernel)
  by_cases b : row (2,3,4) ∈ G
  · by_cases c : row (1,5,7) ∈ G
    · by_cases d : row (2,4,6) ∈ G
      · have e := tiling guard (0,3) c d (by decide +kernel)
        have := cp 3 [(0,3)] (by simp [e]) (by decide) (by decide +kernel)
        omega
      have m : row (0,4,6) ∈ G :=
        lower_triple sh (by decide) (by decide) (by decide) c
      have e := tiling guard (0,6) c b (by decide +kernel)
      have f := tiling guard (2,3) m c (by decide +kernel)
      have gx := ct 42 [(2,4,6)] (by simp [d]) (by decide) (by decide +kernel)
      have hy := cp 9 [(0,6),(2,3)] (by simp [e,f]) (by decide) (by decide +kernel)
      omega
    have e15 := incomplete ins (1,5) 7 c (by decide +kernel)
    by_cases d : row (2,4,6) ∈ G
    · by_cases z : row (0,5,7) ∈ G
      · have m : row (1,3,5) ∈ G :=
          lower_triple sh (by decide) (by decide) (by decide) d
        have e := tiling guard (0,7) m d (by decide +kernel)
        have f := tiling guard (1,3) z d (by decide +kernel)
        have gx := ct 45 [(2,4,7),(1,5,7)] (by simp [a,c]) (by decide) (by decide +kernel)
        have hy := cp 7 [(0,7),(1,3)] (by simp [e,f]) (by decide) (by decide +kernel)
        omega
      have e := incomplete ins (0,5) 7 z (by decide +kernel)
      have gx := ct 43 [(2,4,7),(0,5,7)] (by simp [a,z]) (by decide) (by decide +kernel)
      have hy := cp 8 [(0,5),(2,4)] (by simp [e,e24]) (by decide) (by decide +kernel)
      omega
    by_cases z : row (1,5,6) ∈ G
    · have e := tiling guard (0,7) z b (by decide +kernel)
      have gx := ct 40 [(1,5,7),(2,4,6)] (by simp [c,d]) (by decide) (by decide +kernel)
      have hy := cp 10 [(0,7),(1,5),(2,4)] (by simp [e,e15,e24]) (by decide) (by decide +kernel)
      omega
    have gx := ct 39 [(2,4,6),(1,5,6)] (by simp [d,z]) (by decide) (by decide +kernel)
    have hy := cp 11 [(1,5),(2,4)] (by simp [e15,e24]) (by decide) (by decide +kernel)
    omega
  have := ct 36 [(2,3,4)] (by simp [b]) (by decide) (by decide +kernel)
  omega

end Triples

theorem ls_three_three : LSStatement 3 3 := by
  classical
  apply ls_three_of_interior (by decide)
  intro q G H sh ug uh ins guard above _ large
  let B := eligible 3 3 G
  have sub : H ⊆ B := fun Y m =>
    mem_filter.mpr ⟨in_layer.mpr (uh _ m), ins _ m, guard _ m⟩
  have le := card_le_card sub
  change 20 * 13 < 2 * H.card * 20 at large
  have high : 36 < G.card := above
  have bound := Triples.score (H := B) sh (eligible_shifted sh) ug
    (fun _ m => in_layer.mp (mem_filter.mp m).1)
    (fun _ m => (mem_filter.mp m).2.1)
    (fun _ m => (mem_filter.mp m).2.2) high (by omega)
  change G.card * 13 + H.card * 20 ≤ 56 * 13
  omega

end Erdos1020

#print axioms Erdos1020.ls_three_three
