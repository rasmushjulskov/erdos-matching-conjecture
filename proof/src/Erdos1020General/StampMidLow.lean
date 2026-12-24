import Erdos1020General.MidStairs
import Erdos1020General.StampMid

/-! Lower cutoffs for the medium exclusion at ranks 6 to 28. Domains crossing
a cutoff or the edge of a rank range are retained. -/

namespace Erdos1020.Stamp.Trim
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad Pocket
open Outer.Test (Mid.medium)
open Outer.Test.Mid.Saved (from6 from15 from20 from24)

def withMidLow : Chart
  | .medium => [beyond 96 3,beyond 58 4,between 49 6 14,between 53 15 19,between 55 20 23,
      between 53 24 28]
  | z => withLink z

theorem mid_low_proved : Proven withMidLow := by
  intro z hz
  cases z with
  | medium =>
    intro d hd m r hm hr c u a
    simp only [withMidLow,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mid_proved .medium hz (beyond 96 3) (by simp [withMid]) hm hr c u a
    · exact mid_proved .medium hz (beyond 58 4) (by simp [withMid]) hm hr c u a
    · exact Mid.medium from6 (Or.inl (by decide)) (by decide) c.1 ⟨c.2.1,Or.inr (c.2.2 _ rfl)⟩ a
    · exact Mid.medium from15 (Or.inl (by decide)) (by decide) c.1 ⟨c.2.1,Or.inr (c.2.2 _ rfl)⟩ a
    · exact Mid.medium from20 (Or.inl (by decide)) (by decide) c.1 ⟨c.2.1,Or.inr (c.2.2 _ rfl)⟩ a
    · exact Mid.medium from24 (Or.inl (by decide)) (by decide) c.1 ⟨c.2.1,Or.inr (c.2.2 _ rfl)⟩ a
  | _ => exact link_proved _ hz

theorem after_mid_low (s : Tests withMidLow) : AnalyticInput := solve mid_low_proved s

theorem after_mid_low_credits (h : Credits.Proofs) (s : Credits.Tests withMidLow) : Problem :=
  (Credits.finish h mid_low_proved s).problem

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem mid_low_pieces : (pieces withMidLow .medium).length = 685 := by decide +kernel

#print axioms mid_low_proved
#print axioms after_mid_low
#print axioms after_mid_low_credits
#print axioms mid_low_pieces
end Erdos1020.Stamp.Trim
