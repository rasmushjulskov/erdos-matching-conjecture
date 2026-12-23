import Erdos1020General.StampClosing

/-! No slot is outstanding, so no hypothesis remains. -/
namespace Erdos1020.Stamp.Dispatch.StampTheorem
open Link Slice

theorem erdos_1020 :
    Problem :=
  StampClosing.final_problem (Collect.nothing StampClosing.pending_count)

theorem exact_problem (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) :=
  StampClosing.exact_problem (Collect.nothing StampClosing.pending_count) r hr n k hk hrk

theorem all_sizes (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    EMCStatement r k :=
  StampClosing.all_sizes (Collect.nothing StampClosing.pending_count) r k hr hk

theorem extremizers {n k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) {F : Family n} (u : ∀ X ∈ F, X.card = r) :
    (¬ F.HasHypergraphMatching k ∧ F.card = f n r k) ↔ Rigidity.Winners k r F :=
  StampClosing.extremizers (Collect.nothing StampClosing.pending_count) hk hr u

#print axioms erdos_1020
#print axioms exact_problem
#print axioms all_sizes
#print axioms extremizers
end Erdos1020.Stamp.Dispatch.StampTheorem
