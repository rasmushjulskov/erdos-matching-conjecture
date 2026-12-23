import Erdos1020General.LinkPriceMiddle
import Erdos1020General.LinkPriceDifference

/-! The two middle rosters now require no analytic exclusions.
The only remaining hypotheses are proofs for the retained pieces. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

theorem link_proved : Proven withLink := withLinkProof LinkPrice.proved

theorem after_link (s : Tests withLink) : AnalyticInput :=
  via_link LinkPrice.proved s

theorem after_link_delta (s : ∀ z, z ≠ Region.high → ∀ p ∈ linkDelta z, Done z p) :
    AnalyticInput := via_delta LinkPrice.proved s

theorem after_link_credits (h : Credits.Proofs) (s : Credits.Tests withLink) : Problem :=
  (Credits.finish h link_proved s).problem

#print axioms link_proved
#print axioms after_link
#print axioms after_link_delta
#print axioms after_link_credits
end Erdos1020.Stamp.Trim
