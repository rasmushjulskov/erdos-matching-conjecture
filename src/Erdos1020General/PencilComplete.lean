import Erdos1020General.PencilRectangle
import Erdos1020General.PencilTiles
import Erdos1020General.PencilStrips

/-! The high variance estimate for every parameter, and matching under just the six remaining regions. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Parameters

namespace Calc

theorem corner_complete {m r : ℕ} (hm : 24 ≤ m) (hr : 24 ≤ r) :
    Signs (exactInputs m r) :=
  geometric_cover checked0 checked1 checked2 checked3 checked4 checked5 checked6 hm hr

theorem full : AllSigns := by
  intro m r hm hr
  rcases Nat.lt_or_ge m 24 with h|h
  · exact except_corner hm hr (.inl h)
  rcases Nat.lt_or_ge r 24 with j|j
  · exact except_corner hm hr (.inr j)
  exact corner_complete h j

end Calc

theorem threshold_verified : Threshold := Calc.full.threshold

theorem below_high (p : Frame m r M T) (o : OnLine (m+1) r G H) (ls : LSStatement m r) :
    energy m r G H < 11/10 * (coordinates (m+1) r G H).vStar :=
  threshold_verified p o ls

theorem six_input (w : SixRegions) : AnalyticInput := w.conclusion threshold_verified

theorem sizes_from_six (w : SixRegions) (n r k : ℕ) (hr : 1 ≤ r)
    (hk : 2 ≤ k) : f n r k = if n < k*r then n.choose r else emcBound n r k :=
  w.sizes threshold_verified n r k hr hk

theorem equality_from_six (w : SixRegions) {k : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r)
    (pop : k*r ≤ n) : ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  w.equality threshold_verified hk hr pop

#print axioms Calc.corner_complete
#print axioms Calc.full
#print axioms threshold_verified
#print axioms below_high
#print axioms six_input
#print axioms sizes_from_six
#print axioms equality_from_six
end Erdos1020.Slice.Traces.Pencil
