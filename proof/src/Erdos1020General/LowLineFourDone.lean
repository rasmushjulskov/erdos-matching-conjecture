import Erdos1020General.LowLineDone
import Erdos1020General.LowLineY3Row

/-! The low region at the matching parameter three, on top of the cut `LowLineDone`.
Written by `notes/chord/smooth/four.py`. -/

namespace Erdos1020.LowLine.LowLineFourDone
open Erdos1020.Domains Slice.Traces.Moments Dyad Stamp.Dispatch Stamp.Dispatch.Link
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

/-- The pieces removed from the queue. -/
def out : Region → Spot → Bool := fun z p => LowLineDone.out z p || Third.out z p
theorem empty : Empty out := LowLineDone.empty.or Y3.line.empty

/-- Original positions at the matching parameter three, after the first forty of the pending list. -/
def slots : List ℕ := interval 93 95 ++ interval 1269 1298 ++ interval 1451 1523
theorem slots_size : slots.length = 103 := by decide +kernel
theorem slots_exact : (tailAt 40).filter (selected Third.out) = slots := by decide +kernel
/-- None of them is a position of the earlier cut. -/
theorem slots_new : slots.all (fun i => !(LowLineDone.slots.contains i)) = true := by decide +kernel

/-- Region, piece and digest of every added position are those of the queue. -/
theorem listedY3 : Y3.pieces.all listed = true := by decide +kernel
theorem listed_slots : Y3.pieces.map Prod.fst = slots := by decide +kernel

/-- The matching theorem without signs at the removed positions, for every `n`: neither the
first `n` pending signs nor the later ones include a removed position. -/
theorem after {l : Stamp.Atlas.Layouts} (n : ℕ) (a : Stamp.Atlas.Correct l) (c : Stamp.Credits.Proofs)
    (p : Prefix l 8) (q : Signed l issued three)
    (d : Signed l issued (without out (sliceAt 0 n)))
    (s : Signed l issued (without out (tailAt n))) : Slice.AnalyticInput :=
  without_after empty n a c p q d s

theorem left_after : (without out (tailAt 40)).length = 3645 := by decide +kernel

#print axioms empty
#print axioms slots_exact
#print axioms slots_new
#print axioms listedY3
#print axioms listed_slots
#print axioms after
#print axioms left_after
end Erdos1020.LowLine.LowLineFourDone
