import Erdos1020General.StampSmallWide
import Erdos1020General.StampMidLow

/-! Add the medium-region exclusions to the large-region and small-region ones.
Domains crossing every cutoff are retained. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

def withBands : Chart
  | .medium => withMidLow .medium
  | z => withWide z

theorem bands_proved : Proven withBands := by
  intro z hz
  cases z with
  | medium => exact mid_low_proved .medium hz
  | _ => exact wide_proved _ hz

theorem after_bands (s : Tests withBands) : AnalyticInput := solve bands_proved s

theorem after_bands_credits (h : Credits.Proofs) (s : Credits.Tests withBands) : Problem :=
  (Credits.finish h bands_proved s).problem

#print axioms bands_proved
#print axioms after_bands
#print axioms after_bands_credits
end Erdos1020.Stamp.Trim
