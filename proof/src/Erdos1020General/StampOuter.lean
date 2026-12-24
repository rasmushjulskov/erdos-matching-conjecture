import Erdos1020General.StampSections
import Erdos1020General.OuterGate

/-! Conditional combination of the exterior and far exclusions.
The exterior argument has its own explicit premise. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

def withOuter : Chart
  | .small | .medium => [beyond 96 3]
  | z => analyticFar z

theorem withOuterProof (h : Outer.Goal) : Proven withOuter := by
  intro z hz
  cases z with
  | small =>
    intro d hd m r hm hr c u a
    simp [withOuter] at hd
    subst d
    exact Outer.small h c.1 a
  | medium =>
    intro d hd m r hm hr c u a
    simp [withOuter] at hd
    subst d
    exact Outer.medium h c.1 a
  | far => exact all_far
  | _ => simp [withOuter,analyticFar]

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem outer_small : (pieces withOuter .small).length = 647 := by decide +kernel
theorem outer_medium : (pieces withOuter .medium).length = 792 := by decide +kernel
theorem outer_count : total withOuter = 4781 := by decide +kernel
theorem outer_credits : (zones.flatMap (Credits.remaining withOuter)).length = 4778 :=
  by decide +kernel

theorem after_outer (h : Outer.Goal) (s : Tests withOuter) : AnalyticInput :=
  solve (withOuterProof h) s

theorem after_outer_credits (o : Outer.Goal) (h : Credits.Proofs)
    (s : Credits.Tests withOuter) : Problem :=
  (Credits.finish h (withOuterProof o) s).problem

#print axioms withOuterProof
#print axioms outer_small
#print axioms outer_medium
#print axioms outer_count
#print axioms outer_credits
#print axioms after_outer
#print axioms after_outer_credits
end Erdos1020.Stamp.Trim
