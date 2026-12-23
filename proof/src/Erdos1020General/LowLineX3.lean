import Erdos1020General.RankThreeCert

/-! Rank three as one more line at a fixed rank. The certificate is
`RankThree.certificate`, which holds for every matching parameter `m >= 4`. The
bounds here are those of the other lines at a fixed rank. -/

namespace Erdos1020.LowLine.X3
open Symbolic Slice.Parameters Slice.Certificate Slice.Traces.Moments Dyad Erdos1020.Domains

/-- One certificate for the rank 3 and all matching parameters from 24 to 98. The statement is the body of `Stamp.Strict`. -/
theorem certificate {m : ℕ} (lo : 24 ≤ m) (_ : m ≤ 98) :
    ∃ w : Fin (height (m+1) .low) → ℝ,
    Factored (readAt w) 6 (shapes (m+1) .low) ∧
    ∀ y : ℕ → ℝ, y 0 = 1 → 1/(denominator (Wire.area m 3) .low : ℝ) ≤ y 4 →
    (∀ j < width .low, |y j| ≤ (Score.get (costs (Wire.area m 3) .low) j : ℝ)) →
    weighted y (gathered (target (exactInputs m 3)) (reversed Gate.bank)
      Stamp.Archive.Low.layout (readAt w)) < 0 :=
  RankThree.certificate (m := m) (by omega)

#print axioms certificate
end Erdos1020.LowLine.X3
