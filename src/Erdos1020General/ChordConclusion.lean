import Erdos1020General.ChordObstruction
import Erdos1020General.ThreeRigidity

/-! A single analytic hypothesis for the matching bound and its
extremizers. The hypothesis only concerns rows on k*r-1 labels.
It permits precisely the three smaller two-layer estimates for k ≥ 4. -/

open Finset
noncomputable section
namespace Erdos1020.Slice

def Smaller (k r : ℕ) : Prop :=
  4 ≤ k → LSStatement (k-1) r ∧ LSStatement k (r-1) ∧ LSStatement (k-1) (r-1)

def AnalyticInput : Prop :=
  ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → Smaller k r → Excludes k r

namespace AnalyticInput
variable (a : AnalyticInput)
include a

theorem base : ThreeExclusion := by
  intro r hr
  have c := (excludes_iff (by decide : 2 ≤ 3) (by omega : 2 ≤ r)).mp
    (a 3 r le_rfl hr (fun h => by omega))
  exact ChordCut.iff_empty.mp (c.chord (by decide) (by omega))

theorem step : ChordExclusion := by
  intro k r hk hr u v w
  have c := (excludes_iff (by omega : 2 ≤ k) (by omega : 2 ≤ r)).mp
    (a k r (by omega) hr (fun _ => ⟨u,v,w⟩))
  exact ChordCut.iff_empty.mp (c.chord (by omega) (by omega))

theorem chord (k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) : LSStatement k r :=
  a.step.chord a.base k r hk hr

theorem sharp (k r : ℕ) (hk : 3 ≤ k) (hr : 3 ≤ r) : Rigidity.TightChord k r (k*r-1) := by
  have small : Smaller k r := by
    intro _
    exact ⟨a.chord _ _ (by omega) (by omega),a.chord _ _ (by omega) (by omega),
      a.chord _ _ (by omega) (by omega)⟩
  have c := (excludes_iff (by omega : 2 ≤ k) (by omega : 2 ≤ r)).mp (a k r hk hr small)
  exact c.sharp (by omega) (by omega)

theorem matching (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) : EMCStatement r k :=
  a.step.matching a.base r k hr hk

theorem sizes (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  a.step.sizes a.base n r k hr hk

theorem equality {n k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  Rigidity.all_ranks a.step a.base a.sharp hk hr pop

end AnalyticInput

theorem input_equivalence : AnalyticInput ↔
    ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → LSStatement k r ∧ Rigidity.TightChord k r (k*r-1) := by
  refine ⟨fun a k r hk hr => ⟨a.chord k r (by omega) (by omega),a.sharp k r hk hr⟩,?_⟩
  intro h k r hk hr _
  have s : 2 ≤ k := by omega
  have t : 2 ≤ r := by omega
  exact (excludes_iff s t).mpr ((local_equivalence s t).mpr (h k r hk hr))

/-- The verification can give a score-pattern test in place of
proving classification directly at three rows. -/
theorem from_patterns (three : ThreeExclusion) (pat : ThreePatterns.AtThree)
    (step : ∀ k r : ℕ, 4 ≤ k → 3 ≤ r → Smaller k r → Excludes k r) : AnalyticInput := by
  intro k r hk hr small
  rcases hk.eq_or_lt with rfl | lt
  · have a := (by decide : 2 ≤ 3)
    have b : 2 ≤ r := by omega
    refine (excludes_iff a b).mpr ((local_equivalence a b).mpr
      ⟨ChordCut.iff_empty.mpr (three r hr),?_⟩)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    exact ThreePatterns.tight pat rfl (by omega)
  exact step k r lt hr small

#print axioms AnalyticInput.matching
#print axioms AnalyticInput.sizes
#print axioms AnalyticInput.equality
#print axioms input_equivalence
#print axioms from_patterns
end Erdos1020.Slice
