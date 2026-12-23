import Erdos1020General.StampSmallWideSlots
import Erdos1020General.StampSmallList

/-! The exact ordered lists of slots omitted by the wider small-region cut and
of those still retained, after position 40 of the remaining list. Indices are
the original ones in the list of 4,609. -/

namespace Erdos1020.Stamp.Dispatch.Wide
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim Link

/-- The original indices of the new omissions, in the order of the remaining list. -/
def slots : List ℕ := [278,279] ++ List.range' 957 6 ++ List.range' 3792 19

/-- Every retained slot, in order. All of them are scheduled ones. -/
def left : List ℕ := List.range' 48 193 ++ [242,244,245] ++ List.range' 254 12 ++
  List.range' 274 4 ++ List.range' 280 677 ++ List.range' 963 2829 ++ List.range' 3811 338

theorem slots_size : slots.length = 27 := by decide +kernel
theorem slots_ordered : slots.Pairwise (· < ·) := by decide +kernel
theorem slots_scheduled : slots.all (fun i => decide (i < first)) = true := by decide +kernel
theorem left_size : left.length = 4056 := by simp [left]

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem open_slots : (Small.trim (tailAt 40)).filter dropped = slots := by decide +kernel
theorem open_left : trim (tailAt 40) = left := by decide +kernel
theorem open_size : (trim (tailAt 40)).length = 4056 := by rw [open_left,left_size]

/-- Both small-region cuts together, over the whole issued list. -/
theorem all_slots : (List.range length).filter dropped = slots ++ Small.slots := by
  decide +kernel

theorem corners : (slots.filter fun i => match (issued i).spot with
    | .corner .. => true | _ => false).length = 6 := by decide +kernel
theorem strips : (slots.filter fun i => match (issued i).spot with
    | .horizontal .. => true | _ => false).length = 21 := by decide +kernel

/-- None of the new omissions was omitted before. -/
theorem separate : slots.filter (fun i => Cutoff.dropped i || Small.dropped i) = [] := by
  decide +kernel

/-- Controls. Low ranks and rows below 33 are retained. -/
theorem crossing : ([274,275,276,277,953,956,3773,3791] : List ℕ).map dropped =
    [false,false,false,false,false,false,false,false] := by decide +kernel

#print axioms slots_size
#print axioms slots_ordered
#print axioms slots_scheduled
#print axioms left_size
#print axioms open_slots
#print axioms open_left
#print axioms open_size
#print axioms all_slots
#print axioms corners
#print axioms strips
#print axioms separate
#print axioms crossing
end Erdos1020.Stamp.Dispatch.Wide
