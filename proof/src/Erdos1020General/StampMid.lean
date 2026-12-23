import Erdos1020General.MidExterior
import Erdos1020General.LinkPriceTrim

/-! Combine the medium exclusion from 58 marks and rank 4 with the earlier
cuts. Domains crossing any cutoff are retained. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket

/-- No setup in the medium region is admissible from 58 marks and rank 4 on. -/
theorem medium_excluded {n m r : ℕ} (hm : 58 ≤ m) (hr : 4 ≤ r) {u : Setup n m r}
    (a : Admissible u .medium) : False :=
  Outer.Test.Mid.medium Outer.Test.Mid.Saved.every (Or.inr (by decide)) (by decide) hm
    ⟨hr,Or.inl rfl⟩ a

def withMid : Chart
  | .medium => [beyond 96 3,beyond 58 4]
  | z => withLink z

theorem mid_proved : Proven withMid := by
  intro z hz
  cases z with
  | medium =>
    intro d hd m r hm hr c u a
    simp only [withMid,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact link_proved .medium hz (beyond 96 3) (by simp [withLink,withRank,withOuter])
        hm hr c u a
    · exact medium_excluded c.1 c.2.1 a
  | _ => exact link_proved _ hz

theorem after_mid (s : Tests withMid) : AnalyticInput := solve mid_proved s

theorem after_mid_credits (h : Credits.Proofs) (s : Credits.Tests withMid) : Problem :=
  (Credits.finish h mid_proved s).problem

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem mid_before : (pieces withLink .medium).length = 792 := by decide +kernel
theorem mid_pieces : (pieces withMid .medium).length = 715 := by decide +kernel

#print axioms medium_excluded
#print axioms mid_proved
#print axioms after_mid
#print axioms mid_before
#print axioms mid_pieces
#print axioms after_mid_credits
end Erdos1020.Stamp.Trim
