import Erdos1020General.StampSmallSlots

/-! The exact ordered lists of omitted and retained slots after position 40 of
the remaining list. Indices are the original ones in the list of 4,609. -/

namespace Erdos1020.Stamp.Dispatch.Small
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim Link

/-- The original indices, in the order of the remaining list. -/
def slots : List ℕ :=
  [4275, 4277, 4280, 4281, 4292, 4296, 4299, 4305, 4316, 4318, 4324, 4326, 4328, 4329,
   4331, 4332, 4333, 4336, 4342, 4348, 4353, 4356, 4364, 4365, 4384, 4387, 4390, 4392,
   4395, 4398, 4399, 4407, 4411, 4412, 4413, 4421, 4424, 4425, 4427, 4450, 4451, 4453,
   4469, 4470, 4486, 4506, 4507, 4508, 4511, 4518, 4527, 4534, 4538, 4539, 4540, 4542,
   4566, 4570, 4577, 4578, 4585, 4586, 4589, 4600, 4604, 4607]

/-- Every retained slot, in order. All of them are scheduled ones. -/
def left : List ℕ := List.range' 48 193 ++ [242,244,245] ++ List.range' 254 12 ++
  List.range' 274 3875

theorem slots_size : slots.length = 66 := by decide +kernel
theorem slots_ordered : slots.Pairwise (· < ·) := by decide +kernel
theorem slots_extra : slots.all (fun i => decide (first ≤ i)) = true := by decide +kernel
theorem left_size : left.length = 4083 := by simp [left]

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem all_slots : (List.range length).filter dropped = slots := by decide +kernel
theorem open_slots : (Cutoff.trim (tailAt 40)).filter dropped = slots := by decide +kernel
theorem extra_slots : Cutoff.trim extra = slots := by decide +kernel
theorem open_left : trim (tailAt 40) = left := by decide +kernel

theorem open_size : (trim (tailAt 40)).length = 4083 := by rw [open_left,left_size]

theorem no_extra : trim extra = [] := by decide +kernel

theorem corners : (slots.filter fun i => match (issued i).spot with
    | .corner .. => true | _ => false).length = 47 := by decide +kernel
theorem strips : (slots.filter fun i => match (issued i).spot with
    | .horizontal .. => true | _ => false).length = 19 := by decide +kernel

/-- The new cut and the large one omit different slots. -/
theorem separate : slots.filter Cutoff.dropped = [] := by decide +kernel

/-- Controls. These retained neighbours contain a pair outside the cut. -/
theorem crossing : ([277,279,957,962,3792,3810] : List ℕ).map dropped =
    [false,false,false,false,false,false] := by decide +kernel

#print axioms slots_size
#print axioms slots_ordered
#print axioms slots_extra
#print axioms left_size
#print axioms all_slots
#print axioms open_slots
#print axioms extra_slots
#print axioms open_left
#print axioms open_size
#print axioms no_extra
#print axioms corners
#print axioms strips
#print axioms separate
#print axioms crossing
end Erdos1020.Stamp.Dispatch.Small
