import Erdos1020General.PeakProof
import Erdos1020General.StampPeak
import Erdos1020General.LinkPriceTrim

/-! The large-region exclusion without its premise, alone and together with
the middle exclusion. Domains crossing either cutoff are retained. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

theorem peak_proved : Proven withPeak := withPeakProof Peak.proved

theorem after_large (s : Tests withPeak) : AnalyticInput := after_peak Peak.proved s

theorem after_large_credits (h : Credits.Proofs) (s : Credits.Tests withPeak) : Problem :=
  after_peak_credits Peak.proved h s

/-- No setup in the large region is admissible from length 96 on. -/
theorem large_excluded {n m r : ℕ} (hm : 96 ≤ m) {u : Setup n m r}
    (a : Admissible u .large) : False := Peak.excluded Outer.proved Peak.proved hm a

def withBoth : Chart
  | .large => withPeak .large
  | z => withLink z

theorem both_proved : Proven withBoth := by
  intro z hz
  cases z with
  | large => exact peak_proved _ hz
  | _ => exact link_proved _ hz

theorem after_both (s : Tests withBoth) : AnalyticInput := solve both_proved s

theorem after_both_credits (h : Credits.Proofs) (s : Credits.Tests withBoth) : Problem :=
  (Credits.finish h both_proved s).problem

#print axioms peak_proved
#print axioms after_large
#print axioms after_large_credits
#print axioms large_excluded
#print axioms both_proved
#print axioms after_both
#print axioms after_both_credits
end Erdos1020.Stamp.Trim
