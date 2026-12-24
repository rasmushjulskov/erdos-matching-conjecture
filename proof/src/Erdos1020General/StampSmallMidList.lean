import Erdos1020General.StampSmallMidSlots

/-! The exact ordered lists of slots omitted by the medium-region cut and of
those still retained after slot 113. Indices are the original ones in the list
of 4,609. -/

namespace Erdos1020.Stamp.Dispatch.Bands
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim Link

/-- The original indices of the new omissions, in the order of the remaining list. -/
def slots : List ℕ := [751,752,757] ++ List.range' 760 59 ++ List.range' 3633 5 ++
  List.range' 3647 39

/-- Every retained slot after the first 114, in order. -/
def left : List ℕ := List.range' 114 127 ++ [242,244,245] ++ List.range' 254 12 ++
  List.range' 274 4 ++ List.range' 280 471 ++ List.range' 753 4 ++ [758,759] ++
  List.range' 819 138 ++ List.range' 963 2670 ++ List.range' 3638 9 ++
  List.range' 3686 106 ++ List.range' 3811 338

theorem slots_size : slots.length = 106 := by decide +kernel
theorem left_size : left.length = 3884 := by simp [left]

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem open_slots : (Wide.trim (tailAt 106)).filter dropped = slots := by decide +kernel
theorem open_left : trim (tailAt 106) = left := by decide +kernel
theorem open_size : (trim (tailAt 106)).length = 3884 := by rw [open_left,left_size]

/-- None of the new omissions was omitted before. -/
theorem separate : slots.filter
    (fun i => Cutoff.dropped i || Small.dropped i || Wide.dropped i) = [] := by decide +kernel

/-- Controls. The crossing cases and the neighbours of every run are retained. -/
theorem crossing : ([259,750,753,756,758,759,819,3632,3638,3646,3686] : List ℕ).map dropped =
    List.replicate 11 false := by decide +kernel

#print axioms slots_size
#print axioms left_size
#print axioms open_slots
#print axioms open_left
#print axioms open_size
#print axioms separate
#print axioms crossing
end Erdos1020.Stamp.Dispatch.Bands
