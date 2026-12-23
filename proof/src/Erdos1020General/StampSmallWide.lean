import Erdos1020General.Outer33Closed
import Erdos1020General.StampSmall

/-! Extend the small-region exclusion to 33 marks from rank 5, and to rank 3
from 48 marks. Domains crossing every cutoff are retained. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

def withWide : Chart
  | .small => [beyond 96 3,beyond 48 5,beyond 48 3,beyond 33 5]
  | z => withSmall z

theorem wide_proved : Proven withWide := by
  intro z hz
  cases z with
  | small =>
    intro d hd m r hm hr c u a
    simp only [withWide,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact small_proved .small hz (beyond 96 3) (by simp [withSmall]) hm hr c u a
    · exact Outer.Test.From48.small_empty c.1 a
    · exact Outer.Test.From48.small_empty c.1 a
    · exact Outer.Test.From33.small_empty c.1 c.2.1 a
  | _ => exact small_proved _ hz

theorem after_wide (s : Tests withWide) : AnalyticInput := solve wide_proved s

theorem after_wide_credits (h : Credits.Proofs) (s : Credits.Tests withWide) : Problem :=
  (Credits.finish h wide_proved s).problem

#print axioms wide_proved
#print axioms after_wide
#print axioms after_wide_credits
end Erdos1020.Stamp.Trim
