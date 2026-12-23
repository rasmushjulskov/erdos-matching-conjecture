import Erdos1020General.StampPeakSlots

/-! Composition across large-region omissions. All offsets are positions
in the old 4,416 element list. Only the demands inside an interval change.
In particular a whole interval can be certified by the empty list. -/
namespace Erdos1020.Stamp.Dispatch.Cutoff
open Link
variable {l : Atlas.Layouts} {a n d : ℕ} {ids : List ℕ}

theorem trim_split (a n : ℕ) :
    trim (tailAt a) = trim (sliceAt a n) ++ trim (tailAt (a+n)) := by
  rw [← slice_split a n]
  exact List.filter_append _ _

theorem Short.read (e : trim (sliceAt a n) = ids) (s : Signed l issued ids) :
    Short l a n := by
  unfold Short
  rw [e]
  exact s

theorem Short.empty (e : trim (sliceAt a n) = []) : Short l a n := by
  apply Short.read e
  intro i hi
  simp at hi

theorem Short.resume (p : Short l a n) (s : Signed l issued (trim (tailAt (a+n)))) :
    Signed l issued (trim (tailAt a)) := by
  rw [trim_split a n]
  exact Signed.append p s

theorem Short.finish (p : Short l a (4416-a)) : Signed l issued (trim (tailAt a)) := by
  apply p.resume
  have e : tailAt (a + (4416-a)) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [tail_size]
    omega
  rw [e]
  intro i hi
  simp [trim] at hi

theorem requirements (a n : ℕ) :
    Signed l issued (trim (tailAt a)) ↔ Short l a n ∧ Signed l issued (trim (tailAt (a+n))) := by
  refine ⟨?_,fun h => h.1.resume h.2⟩
  rw [trim_split a n]
  intro h
  exact ⟨fun i hi => h i (List.mem_append_left _ hi),
         fun i hi => h i (List.mem_append_right _ hi)⟩

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem first_gap : trim (sliceAt 248 8) = [] := by decide +kernel
theorem last_gap : trim (sliceAt 4131 125) = [] := by decide +kernel

theorem across_first : trim (sliceAt 247 10) = [265,274] := by decide +kernel
theorem across_last : trim (sliceAt 4130 129) = [4148,4275,4277] := by decide +kernel

theorem past_first : trim (tailAt 248) = trim (tailAt 256) := by
  rw [trim_split 248 8,first_gap,List.nil_append]

theorem after_schedule : trim (tailAt 4131) = trim extra := by
  rw [trim_split 4131 125,last_gap,List.nil_append]
  exact congrArg trim last_part

theorem scheduled_and_extra (h : a ≤ 4131) :
    Signed l issued (trim (tailAt a)) ↔ Short l a (4131-a) ∧ Signed l issued (trim extra) := by
  rw [requirements a (4131-a),Nat.add_sub_of_le h,after_schedule]

theorem scheduled_count : (trim (sliceAt 40 4091)).length = 4083 := by
  have h := congrArg List.length (trim_split 40 4091)
  change (trim (tailAt 40)).length =
    (trim (sliceAt 40 4091) ++ trim (tailAt 4131)).length at h
  rw [open_size,List.length_append,after_schedule,open_extra] at h
  omega

theorem after_114 : (trim (tailAt 106)).length = 4083 := by
  have h := congrArg List.length (trim_split 40 66)
  have e : (trim (sliceAt 40 66)).length = 66 := by decide +kernel
  rw [open_size,List.length_append,e] at h
  change 4149 = 66 + (trim (tailAt 106)).length at h
  omega

theorem scheduled_114 : (trim (sliceAt 106 4025)).length = 4017 := by
  have h := congrArg List.length (trim_split 106 4025)
  change (trim (tailAt 106)).length =
    (trim (sliceAt 106 4025) ++ trim (tailAt 4131)).length at h
  rw [after_114,List.length_append,after_schedule,open_extra] at h
  omega

#print axioms trim_split
#print axioms Short.read
#print axioms Short.empty
#print axioms Short.resume
#print axioms Short.finish
#print axioms requirements
#print axioms first_gap
#print axioms last_gap
#print axioms across_first
#print axioms across_last
#print axioms past_first
#print axioms after_schedule
#print axioms scheduled_and_extra
#print axioms scheduled_count
#print axioms after_114
#print axioms scheduled_114
end Erdos1020.Stamp.Dispatch.Cutoff
