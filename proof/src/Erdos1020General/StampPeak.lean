import Erdos1020General.StampLow
import Erdos1020General.PeakGoal

/-! Address list if the large-region cut is proved. All crossing domains remain. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

def withPeak : Chart
  | .large => [beyond 96 3]
  | z => withRank z

theorem withPeakProof (h : Peak.Goal) : Proven withPeak := by
  intro z hz
  cases z with
  | large =>
    intro d hd m r hm hr c u a
    simp [withPeak] at hd
    subst d
    exact Peak.excluded Outer.proved h c.1 a
  | _ => exact rank_proved _ hz

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem peak_large : (pieces withPeak .large).length = 673 := by decide +kernel
theorem peak_count : total withPeak = 4384 := by decide +kernel
theorem peak_credits : (zones.flatMap (Credits.remaining withPeak)).length = 4382 :=
  by decide +kernel

theorem after_peak (h : Peak.Goal) (s : Tests withPeak) : AnalyticInput :=
  solve (withPeakProof h) s

theorem after_peak_credits (o : Peak.Goal) (h : Credits.Proofs)
    (s : Credits.Tests withPeak) : Problem :=
  (Credits.finish h (withPeakProof o) s).problem

#print axioms withPeakProof
#print axioms peak_large
#print axioms peak_count
#print axioms peak_credits
#print axioms after_peak
#print axioms after_peak_credits
end Erdos1020.Stamp.Trim
