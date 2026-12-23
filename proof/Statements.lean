import Erdos1020General.StampTheorem

/-!
The results without a hypothesis. To read them, see `f`, `EMCStatement` and what they use in `Definitions.lean`,
`Family` in `TwinShift.lean`, and `Rigidity.Winners` with the definitions it uses in `PairAll.lean`.
-/

namespace Erdos1020.Proved
open Slice Stamp.Dispatch

/-- Problem 1020 as the public formulation states it. -/
theorem problem (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) :=
  StampTheorem.erdos_1020 r hr n k hk hrk

/-- The same value for all ranks `r ≥ 1`. -/
theorem sizes (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) : EMCStatement r k :=
  StampTheorem.all_sizes r k hr hk

/-- The families that attain the maximum. -/
theorem maximizers {n k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) {F : Family n} (u : ∀ X ∈ F, X.card = r) :
    (¬ F.HasHypergraphMatching k ∧ F.card = f n r k) ↔ Rigidity.Winners k r F :=
  StampTheorem.extremizers hk hr u

end Erdos1020.Proved

#print axioms Erdos1020.Proved.problem
#print axioms Erdos1020.Proved.sizes
#print axioms Erdos1020.Proved.maximizers
