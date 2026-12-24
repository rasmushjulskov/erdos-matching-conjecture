import Erdos1020General.RankThreeLink

/-! The low region at rank three, with one certificate for every matching
parameter at least four. The weights are polynomials in the parameter.
The statement is the body of `Stamp.Strict`, so this module does not
depend on the proofs of the shared strips. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Parameters Slice.Certificate Slice.Traces.Moments Dyad Erdos1020.Domains

theorem certificate {m : ℕ} (hm : 4 ≤ m) :
    ∃ w : Fin (height (m+1) .low) → ℝ,
    Factored (readAt w) 6 (shapes (m+1) .low) ∧
    ∀ y : ℕ → ℝ, y 0 = 1 → 1/(denominator (Wire.area m 3) .low : ℝ) ≤ y 4 →
    (∀ j < width .low, |y j| ≤ (Score.get (costs (Wire.area m 3) .low) j : ℝ)) →
    weighted y (gathered (target (exactInputs m 3)) (reversed Gate.bank)
      Stamp.Archive.Low.layout (readAt w)) < 0 := by
  have M : (0:ℝ) ≤ (m:ℝ)-4 := by linarith [show (4:ℝ) ≤ m by exact_mod_cast hm]
  have positive : 0 < real ((m:ℝ)-4) 128 28 Low.common :=
    (real_law _ 128 28 Low.common).pos M (by decide +kernel)
  refine ⟨fun i => weight ((m:ℝ)-4) Low.weights i.val,?_,?_⟩
  · rw [Low.read hm,Low.shapes_eq hm]
    exact walked (Low.blocks _) _ _ Low.walk_ok
  · intro y y0 _ hy
    rw [Low.read hm,Low.scores]
    exact verdict (n := 601) M positive (Low.value hm) Low.spans Low.last (by norm_num)
      (fun j _ => Low.cap_small j) y0 fun j hj =>
        (hy j hj).trans (by exact_mod_cast Low.cap_ok hm j)

#print axioms certificate
end Erdos1020.RankThree
