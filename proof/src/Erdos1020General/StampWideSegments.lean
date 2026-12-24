import Erdos1020General.StampSmallWideList
import Erdos1020General.StampPeakSegments

/-! The offsets are still those of Link.pending 8. The list inside a segment
filters out the large cases and both sets of small cases. -/
namespace Erdos1020.Stamp.Dispatch.Wide
open Link
variable {l : Atlas.Layouts} {a n : ℕ} {ids : List ℕ}

theorem trim_split (a n : ℕ) :
    trim (tailAt a) = trim (sliceAt a n) ++ trim (tailAt (a+n)) := by
  rw [← slice_split a n]
  simp only [trim, Small.trim, Cutoff.trim, List.filter_append]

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
  simp [trim, Small.trim, Cutoff.trim] at hi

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

/-- The extra list contained 160 slots. All now have analytic proofs. -/
theorem extra_nil : trim extra = [] := by decide +kernel

/-- All remaining scheduled indices stop at original slot 4148. -/
theorem past_end : trim (tailAt 4131) = [] := by decide +kernel

theorem scheduled_iff (h : a ≤ 4131) :
    Signed l issued (trim (tailAt a)) ↔ Short l a (4131-a) := by
  rw [requirements a (4131-a), Nat.add_sub_of_le h, past_end]
  exact ⟨fun t => t.1, fun p => ⟨p, by intro i hi; simp at hi⟩⟩

theorem large_gap : trim (sliceAt 248 8) = [] := by decide +kernel
theorem low_rank_gap : trim (sliceAt 260 2) = [] := by decide +kernel
theorem corner_gap : trim (sliceAt 939 6) = [] := by decide +kernel
theorem strip_gap : trim (sliceAt 3774 19) = [] := by decide +kernel
theorem end_gap : trim (sliceAt 4131 285) = [] := by decide +kernel

theorem across_low_rank : trim (sliceAt 258 5) = [276,277,280] := by decide +kernel
theorem across_corner : trim (sliceAt 938 8) = [956,963] := by decide +kernel
theorem across_strip : trim (sliceAt 3773 21) = [3791,3811] := by decide +kernel
theorem across_end : trim (sliceAt 4130 286) = [4148] := by decide +kernel

#print axioms trim_split
#print axioms Short.read
#print axioms Short.empty
#print axioms Short.resume
#print axioms Short.finish
#print axioms requirements
#print axioms extra_nil
#print axioms past_end
#print axioms scheduled_iff
#print axioms large_gap
#print axioms low_rank_gap
#print axioms corner_gap
#print axioms strip_gap
#print axioms end_gap
#print axioms across_low_rank
#print axioms across_corner
#print axioms across_strip
#print axioms across_end
end Erdos1020.Stamp.Dispatch.Wide
