import Erdos1020General.RankEnd
import Erdos1020General.StampRank

/-! No analytic hypotheses remain on the far, exterior and low cuts. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

theorem rank_proved : Proven withRank := withRankProof Low.proved

theorem after_low (s : Tests withRank) : AnalyticInput := after_rank Low.proved s

theorem after_low_credits (h : Credits.Proofs) (s : Credits.Tests withRank) : Problem :=
  after_rank_credits Low.proved h s

#print axioms rank_proved
#print axioms after_low
#print axioms after_low_credits
end Erdos1020.Stamp.Trim
