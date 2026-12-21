import Erdos1020General.TraceSelected

/-! Large matching sizes in the exterior gap use just two of the
three available smaller chords. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

theorem Frame.exterior_gap (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) (hm : 15 ≤ m)
    (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1)) :
    1/25 < mass m r G H T ∧ (5 ≤ r → 1/20 < mass m r G H T) :=
  p.gap o hit ls hm (p.links o hm (p.selected o.toPair lt))

theorem exterior_large (hm : 15 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (o : Obstruction (m+1) r G H) (ls : LSStatement m r) (lt : LSStatement (m+1) (r-1)) :
    3/100 < exteriorAverage (m+1) r G H ∧
      1/(2*((m:ℝ)+1)) < exteriorAverage (m+1) r G H := by
  have p := initial (by omega) hr pop
  exact large_window hm hr pop o ls (p.links o.toOnLine hm (p.selected o.toPair lt))

def SmallExterior : Prop :=
  ∀ m r : ℕ, 3 ≤ m → m ≤ 14 → 3 ≤ r → LSStatement m (r-1) →
    ∀ (G : Family ((m+1)*r-1)) (H : Row ((m+1)*r-1) → ℝ), Obstruction (m+1) r G H →
      3/100 ≤ exteriorAverage (m+1) r G H

theorem exterior_of_small (e : SmallExterior) : ExteriorInput := by
  intro m r hm hr s G H o
  have g := s (by omega)
  rcases le_or_gt m 14 with h | h
  · exact e m r hm h hr g.2.2 G H o
  exact (exterior_large h hr rfl o g.1 g.2.1).1.le

theorem windows_of_small (e : SmallExterior) : BoundsInput :=
  window_of_exterior (exterior_of_small e)

#print axioms Frame.exterior_gap
#print axioms exterior_large
#print axioms windows_of_small
end Erdos1020.Slice.Traces
