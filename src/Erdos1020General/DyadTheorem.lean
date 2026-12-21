import Erdos1020General.DyadSpots

/-! The exact matching number and all equality cases from acceptance of the finite sign calculation. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Slice EMC EMC.Spec
noncomputable section

theorem Passed.complete (h : Passed) : AnalyticInput :=
  h.analytic input_law

theorem Passed.erdos_1020 (h : Passed) (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    EMCStatement r k :=
  h.complete.matching r k hr hk

theorem Passed.sizes (h : Passed) (n r k : ℕ) (hr : 1 ≤ r)
    (hk : 2 ≤ k) : f n r k = if n < k*r then n.choose r else emcBound n r k :=
  h.complete.sizes n r k hr hk

theorem Passed.equality (h : Passed)
    {r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  h.complete.equality hk hr pop

theorem erdos_1020 {w : Domains.Region → Spot → ByteArray} (ok : verify w = true)
    (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) : EMCStatement r k :=
  (verify_passed ok).erdos_1020 r k hr hk

theorem sizes {w : Domains.Region → Spot → ByteArray} (ok : verify w = true)
    (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  (verify_passed ok).sizes n r k hr hk

theorem equality {w : Domains.Region → Spot → ByteArray} (ok : verify w = true)
    {r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  (verify_passed ok).equality hk hr pop

end

#print axioms Passed.complete
#print axioms Passed.erdos_1020
#print axioms Passed.sizes
#print axioms Passed.equality
#print axioms erdos_1020
#print axioms sizes
#print axioms equality
end Erdos1020.Dyad
