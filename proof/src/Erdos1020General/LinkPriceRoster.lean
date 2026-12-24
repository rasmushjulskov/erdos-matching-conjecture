import Erdos1020General.LinkPriceGate
import Erdos1020General.StampLow

/-! Address accounting, conditional on the middle exclusion. No witness
data change. The earlier paper comparison already counted 105 middle
addresses which are still present in the rank roster. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

def withLink : Chart
  | .middle => [between 49 3 3, beyond 96 4, beyond 72 10, beyond 64 24]
  | z => withRank z

def beforeLink : Chart
  | .middle => paper .middle
  | z => withRank z

theorem withLinkProof (h : LinkPrice.Goal) : Proven withLink := by
  intro z hz
  cases z with
  | middle =>
    intro d hd m r hm hr c u a
    refine LinkPrice.excluded h ?_ a
    simp [withLink] at hd
    rcases hd with rfl | rfl | rfl | rfl
    all_goals
      simp [Band.contains,between,beyond] at c
      unfold LinkPrice.Range
      omega
  | _ => exact rank_proved _ hz

def linkAdded := (pieces beforeLink .middle).filter fun p => !retain withLink .middle p

/-- Select only the 77 incremental addresses for omission, leaving every
other member of the rank list in place. -/
def linkDelta (z : Region) :=
  (pieces withRank z).filter fun p => retain withLink z p || !retain beforeLink z p

theorem via_link (h : LinkPrice.Goal) (s : Tests withLink) : AnalyticInput :=
  solve (withLinkProof h) s

theorem via_delta (h : LinkPrice.Goal)
    (s : ∀ z, z ≠ Region.high → ∀ p ∈ linkDelta z, Done z p) : AnalyticInput := by
  apply via_link h
  intro z hz p hp
  obtain ⟨todo,kept⟩ := List.mem_filter.mp hp
  apply s z hz
  apply List.mem_filter.mpr
  refine ⟨List.mem_filter.mpr ⟨todo,?_⟩,by simp [kept]⟩
  cases z with
  | middle => rfl
  | _ => exact kept

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 16384

theorem link_prior_count : total beforeLink = 4506 := by decide +kernel
theorem link_added_count : linkAdded.length = 77 := by decide +kernel
theorem link_lines : (linkAdded.filter fun p => match p with
    | .horizontal .. => true | _ => false).length = 58 := by decide +kernel
theorem link_corners : (linkAdded.filter fun p => match p with
    | .corner .. => true | _ => false).length = 19 := by decide +kernel
theorem link_delta_count : (zones.flatMap linkDelta).length = 4534 := by decide +kernel
theorem link_middle : (pieces withLink .middle).length = 811 := by decide +kernel
theorem link_count : total withLink = 4429 := by decide +kernel
theorem link_credits : (zones.flatMap (Credits.remaining withLink)).length = 4427 :=
  by decide +kernel

#print axioms withLinkProof
#print axioms via_link
#print axioms via_delta
#print axioms link_prior_count
#print axioms link_added_count
#print axioms link_lines
#print axioms link_corners
#print axioms link_delta_count
#print axioms link_middle
#print axioms link_count
#print axioms link_credits
end Erdos1020.Stamp.Trim
