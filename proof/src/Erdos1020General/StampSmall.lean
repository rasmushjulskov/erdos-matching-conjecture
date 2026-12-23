import Erdos1020General.Outer48Closed
import Erdos1020General.StampPeakClosed

/-! Combine the small-region exclusion from 48 marks and rank 5 with the
earlier cuts. Domains crossing any cutoff are retained. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

def withSmall : Chart
  | .small => [beyond 96 3,beyond 48 5]
  | z => withBoth z

theorem small_proved : Proven withSmall := by
  intro z hz
  cases z with
  | small =>
    intro d hd m r hm hr c u a
    simp only [withSmall,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact both_proved .small hz (beyond 96 3) (by simp [withBoth,withLink,withRank,withOuter])
        hm hr c u a
    · exact Outer.Test.From48.small_empty c.1 a
  | _ => exact both_proved _ hz

theorem after_small (s : Tests withSmall) : AnalyticInput := solve small_proved s

theorem after_small_credits (h : Credits.Proofs) (s : Credits.Tests withSmall) : Problem :=
  (Credits.finish h small_proved s).problem

#print axioms small_proved
#print axioms after_small
#print axioms after_small_credits
end Erdos1020.Stamp.Trim
