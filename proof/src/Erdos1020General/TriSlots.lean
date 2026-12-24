import Erdos1020General.TriSpots
import Erdos1020General.StampProgress

/-! The positions of the issued queue whose sign is no longer needed, because
their matching number is two. Numbering of the queue does not change. -/

namespace Erdos1020.Stamp.Dispatch.Link
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim
variable {l : Atlas.Layouts} {ids : List ℕ} {i t : ℕ}
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

def slotTwo (i : ℕ) : Bool := atTwo (issued i).spot
/-- What is left of a list of positions. -/
def withoutTwo (ids : List ℕ) := ids.filter fun i => !(slotTwo i)

theorem withoutTwo_spec : i ∈ withoutTwo ids ↔ i ∈ ids ∧ slotTwo i = false := by simp [withoutTwo]

/-- The signs at matching number two can be left out of the final assembly. -/
theorem assembled_withoutTwo (a : Atlas.Correct l) (h : Credits.Proofs)
    (s : Signed l issued (withoutTwo (kept .full issued))) : AnalyticInput := by
  apply Credits.finish h link_proved
  intro z hz p hp
  cases e2 : atTwo p with
  | true => exact done_atTwo e2
  | false =>
    obtain ⟨index,b⟩ := linked z hz
    obtain ⟨i,hi,e⟩ := locate .full b.1 b.2 hp
    apply Receipt.done (l := l) _ a hz
    obtain ⟨ez,ep⟩ := Prod.mk.inj e
    rw [← ez,← ep]
    intro m r hm hr w
    exact s i (withoutTwo_spec.mpr ⟨hi,by rw [slotTwo,ep]; exact e2⟩) hm hr w

/-- Continue after `n` of the pending positions. -/
theorem withoutTwo_after (n : ℕ) (a : Atlas.Correct l) (h : Credits.Proofs)
    (p : Prefix l 8) (q : Signed l issued three) (d : Segment l 0 n)
    (s : Signed l issued (withoutTwo (tailAt n))) : AnalyticInput := by
  apply assembled_withoutTwo a h
  intro i hi m r hm hr w
  obtain ⟨k,o⟩ := withoutTwo_spec.mp hi
  by_cases u : i < 8
  · exact p i u k hm hr w
  by_cases f : i ∈ three
  · exact q i f hm hr w
  have g : i ∈ tailAt 0 := (pending_spec (by decide)).mpr ⟨Nat.le_of_not_lt u,k,f⟩
  rw [← slice_split 0 n,Nat.zero_add] at g
  rcases List.mem_append.mp g with c | c
  · exact d i c hm hr w
  · exact s i (withoutTwo_spec.mpr ⟨c,o⟩) hm hr w

theorem withoutTwo_size (ids : List ℕ) : (withoutTwo ids).length + (ids.filter slotTwo).length = ids.length :=
  partition_size ids slotTwo

/-- Original positions with matching number two, after the first forty of the
pending list. -/
def dropTwo : List ℕ := interval 963 996 ++ interval 1031 1069 ++ interval 1127 1129 ++ interval 1135 1155 ++
  interval 1174 1269 ++ interval 1298 1451 ++ interval 1523 1525 ++ interval 1530 1550 ++
  interval 1571 1595 ++ interval 1629 1667 ++ interval 1723 1731 ++ interval 1737 1757

theorem dropTwo_size : dropTwo.length = 453 := by decide +kernel
theorem dropTwo_slots : (tailAt 40).filter slotTwo = dropTwo := by decide +kernel
theorem dropTwo_all : (kept .full issued).filter slotTwo = dropTwo := by decide +kernel

theorem left_after : (withoutTwo (tailAt 40)).length = 3923 := by
  have h := withoutTwo_size (tailAt 40)
  rw [dropTwo_slots,dropTwo_size,tail_size] at h
  omega

#print axioms dropTwo_slots
#print axioms dropTwo_all
#print axioms left_after
#print axioms assembled_withoutTwo
#print axioms withoutTwo_after
end Erdos1020.Stamp.Dispatch.Link
