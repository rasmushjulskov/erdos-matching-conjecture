import Erdos1020General.SectionReviewed
import Erdos1020General.SectionInfinity
import Erdos1020General.StampCounts
import Erdos1020General.StampCredits

/-! The far comparison is unconditional on the listed bands. The remaining
pieces still have to be checked, with no premise about any other cutoff. -/

namespace Erdos1020.Stamp.Trim

open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket
open Slice.Ordered.Sections

def analyticFar : Chart
  | .far => sectionBands
  | _ => []

theorem all_far : FarProof sectionBands := by
  intro d hd m r hm hr e u
  rcases le_or_gt 16 m with z|z
  · exact far_large z
  apply far_reviewed
  simp [sectionBands] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Band.contains,between,beyond] at e
    unfold Reviewed
    omega

theorem far_proved : Proven analyticFar := by
  intro z hz
  cases z with
  | far => exact all_far
  | _ => simp [analyticFar]

theorem add_far (h : ∀ z, z ≠ Region.high → z ≠ Region.far → ∀ d ∈ paper z,
    ∀ {m r}, 2 ≤ m → 3 ≤ r → Band.contains d m r →
      ∀ u : Setup ((m+1)*r-1) m r, ¬ Admissible u z) : Proven sections :=
  replace_ok h all_far

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem far_remaining : (pieces analyticFar .far).length = 220 := by decide +kernel

theorem far_count : total analyticFar = 5286 := by decide +kernel

theorem far_credits : (zones.flatMap (Credits.remaining analyticFar)).length = 5283 :=
  by decide +kernel

theorem after_far (s : Tests analyticFar) : AnalyticInput :=
  solve far_proved s

theorem after_credits (h : Credits.Proofs) (s : Credits.Tests analyticFar) : Problem :=
  (Credits.finish h far_proved s).problem

#print axioms all_far
#print axioms far_proved
#print axioms add_far
#print axioms far_remaining
#print axioms far_count
#print axioms far_credits
#print axioms after_far
#print axioms after_credits
end Erdos1020.Stamp.Trim
