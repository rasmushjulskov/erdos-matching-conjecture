import Erdos1020General.ChordMass

/-! A single induction beginning at four rows. The remaining analytic
inputs can be stated just for cuts, without formally assuming LS(4,r). -/

namespace Erdos1020
open Finset Twin

/-- The three-row calculation must exclude just the shifted crossings. -/
def ThreeExclusion : Prop :=
  ∀ r : ℕ, 3 ≤ r → IsEmpty (ChordCut 3 r (3*r-1))

namespace ChordExclusion

theorem inputs (step : ChordExclusion) (base : ThreeExclusion) : ChordInputs := by
  have three (d : ℕ) (hd : 2 ≤ d) : LSStatement 3 d := by
    rcases hd.eq_or_lt with rfl | lt
    · exact ls_graph 3 (by decide)
    exact ChordCut.iff_empty.mpr (base d lt)
  have four (d : ℕ) (hd : 2 ≤ d) : LSStatement 4 d := by
    induction d, hd using Nat.le_induction with
    | base => exact ls_graph 4 (by decide)
    | succ r h ih =>
      apply ChordCut.iff_empty.mpr
      exact step 4 (r+1) le_rfl (by omega) (three _ (by omega)) ih (three _ h)
  refine ⟨fun d h => three d (by omega), fun d h => four d (by omega), ?_⟩
  intro k r hk hr a b c
  exact ChordCut.iff_empty.mpr (step k r (by omega) hr a b c)

theorem chord (step : ChordExclusion) (base : ThreeExclusion) (k r : ℕ)
    (hk : 2 ≤ k) (hr : 2 ≤ r) : LSStatement k r :=
  (step.inputs base).chord k r hk hr

theorem matching (step : ChordExclusion) (base : ThreeExclusion) (r k : ℕ)
    (hr : 1 ≤ r) (hk : 2 ≤ k) : EMCStatement r k :=
  (step.inputs base).matching r k hr hk

theorem sizes (step : ChordExclusion) (base : ThreeExclusion) (n r k : ℕ)
    (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  (step.inputs base).all_sizes n r k hr hk

#print axioms inputs
#print axioms chord
#print axioms matching
#print axioms sizes

end ChordExclusion

/-- The fully quantified pair of local exclusions is equivalent to all
two-layer inequalities at positive matching size and rank at least two. -/
theorem chord_equivalence : ThreeExclusion ∧ ChordExclusion ↔
    ∀ k r : ℕ, 2 ≤ k → 2 ≤ r → LSStatement k r := by
  constructor
  · exact fun h => h.2.chord h.1
  intro h
  constructor
  · exact fun r hr => ChordCut.iff_empty.mp (h 3 r (by decide) (by omega))
  intro k r hk hr _ _ _
  exact ChordCut.iff_empty.mp (h k r (by omega) (by omega))

#print axioms chord_equivalence
end Erdos1020
