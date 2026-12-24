import Erdos1020General.StampOuter
import Erdos1020General.OuterClosed

/-! No analytic assumptions left in the combined far and exterior exclusions. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

theorem exterior_proved : Proven withOuter := withOuterProof Outer.proved

theorem after_exterior (s : Tests withOuter) : AnalyticInput :=
  after_outer Outer.proved s

theorem after_exterior_credits (h : Credits.Proofs) (s : Credits.Tests withOuter) : Problem :=
  after_outer_credits Outer.proved h s

#print axioms exterior_proved
#print axioms after_exterior
#print axioms after_exterior_credits
end Erdos1020.Stamp.Trim
