import Erdos1020General.StampExterior
import Erdos1020General.RankGoal

/-! Address list if the variance cut is proved. All crossing domains remain. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

def withRank : Chart
  | .low => [beyond 96 3]
  | z => withOuter z

theorem withRankProof (h : Low.Goal) : Proven withRank := by
  intro z hz
  cases z with
  | low =>
    intro d hd m r hm hr c u a
    simp [withRank] at hd
    subst d
    exact Low.excluded Outer.proved h c.1 a
  | _ => exact exterior_proved _ hz

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem rank_low : (pieces withRank .low).length = 1059 := by decide +kernel
theorem rank_count : total withRank = 4611 := by decide +kernel
theorem rank_credits : (zones.flatMap (Credits.remaining withRank)).length = 4609 :=
  by decide +kernel

theorem after_rank (h : Low.Goal) (s : Tests withRank) : AnalyticInput :=
  solve (withRankProof h) s

theorem after_rank_credits (o : Low.Goal) (h : Credits.Proofs)
    (s : Credits.Tests withRank) : Problem :=
  (Credits.finish h (withRankProof o) s).problem

#print axioms withRankProof
#print axioms rank_low
#print axioms rank_count
#print axioms rank_credits
#print axioms after_rank
#print axioms after_rank_credits
end Erdos1020.Stamp.Trim
