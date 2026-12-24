import Erdos1020General.StampExclusion
import Erdos1020General.TriSlots

/-! The queue after the large, small, medium and matching-number-two
exclusions together. Every number is an original position in the issued list.
Nothing is asserted about the numerical sign at an omitted position. -/

namespace Erdos1020.Stamp.Dispatch.Rows
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim Link
variable {i n : ℕ} {l : Atlas.Layouts}

/-- Omit the positions of the earlier cuts, then those with matching number two. -/
def trim (ids : List ℕ) := withoutTwo (Bands.trim ids)

theorem trim_spec {ids : List ℕ} : i ∈ trim ids ↔ i ∈ Bands.trim ids ∧ slotTwo i = false :=
  withoutTwo_spec

theorem sound : Exclusion.Sound (fun _ p => atTwo p) :=
  fun _ _ _ e => done_atTwo e

theorem assembled (a : Atlas.Correct l) (h : Credits.Proofs)
    (s : Signed l issued (trim (kept .full issued))) : AnalyticInput :=
  Exclusion.assembled sound a h s

/-- The existing prefix enters at the same offset by Bands.Short.of_wide. -/
theorem resume (a : Atlas.Correct l) (c : Credits.Proofs)
    (eight : Prefix l 8) (pilots : Signed l issued three) (done : Bands.Short l 0 n)
    (s : Signed l issued (trim (tailAt n))) : AnalyticInput :=
  Exclusion.resume sound a c eight pilots done s

theorem matching (a : Atlas.Correct l) (c : Credits.Proofs)
    (eight : Prefix l 8) (pilots : Signed l issued three) (done : Bands.Short l 0 n)
    (s : Signed l issued (trim (tailAt n))) : Problem :=
  (resume a c eight pilots done s).problem

/-- The positions left after the proof through slot 113. -/
def later : List ℕ :=
  List.range' 114 127 ++
  List.range' 242 1 ++
  List.range' 244 2 ++
  List.range' 254 12 ++
  List.range' 274 4 ++
  List.range' 280 471 ++
  List.range' 753 4 ++
  List.range' 758 2 ++
  List.range' 819 138 ++
  List.range' 996 35 ++
  List.range' 1069 58 ++
  List.range' 1129 6 ++
  List.range' 1155 19 ++
  List.range' 1269 29 ++
  List.range' 1451 72 ++
  List.range' 1525 5 ++
  List.range' 1550 21 ++
  List.range' 1595 34 ++
  List.range' 1667 56 ++
  List.range' 1731 6 ++
  List.range' 1757 1876 ++
  List.range' 3638 9 ++
  List.range' 3686 106 ++
  List.range' 3811 338

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

/-- Filter the old work lists in their original order. -/
def newly (i : ℕ) := Bands.dropped i || slotTwo i
def survivors (ids : List ℕ) := ids.filter fun i => !(newly i)
def removed := Wide.later.filter newly
def waived (i : ℕ) := Wide.waived i || newly i
def omissions := (List.range first).filter waived

theorem remaining : trim (tailAt 106) = later := by
  rw [trim,Bands.open_left]
  decide +kernel

theorem after_114 : (trim (tailAt 106)).length = 3431 := by rw [remaining]; simp [later]

theorem two_only : Bands.left.filter slotTwo = dropTwo := by decide +kernel
theorem no_overlap : dropTwo.filter Bands.dropped = [] := by decide +kernel
theorem removed_eq : removed = Bands.slots.take 62 ++ dropTwo ++ Bands.slots.drop 62 := by
  decide +kernel

theorem removed_size : removed.length = 559 := by rw [removed_eq]; decide +kernel

theorem none_left : (trim (kept .full issued)).filter slotTwo = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro i hi
  simp [(trim_spec.mp hi).2]

theorem survivors_spec {ids : List ℕ} :
    i ∈ survivors ids ↔ i ∈ ids ∧ newly i = false := by simp [survivors]

theorem filter_later : survivors Wide.later = later := by decide +kernel

theorem later_nodup : later.Nodup := by
  rw [← filter_later]
  exact Wide.later_nodup.filter _

theorem later_iff :
    i ∈ later ↔ 114 ≤ i ∧ i < first ∧ waived i = false := by
  rw [← filter_later, survivors_spec, Wide.later_iff]
  simp [waived, and_assoc]

theorem removed_iff : i ∈ removed ↔ i ∈ Wide.later ∧ newly i = true := List.mem_filter

theorem disjoint (h : i ∈ removed) : i ∉ later := by
  rw [← filter_later, survivors_spec]
  exact fun k => Bool.false_ne_true (k.2.symm.trans (removed_iff.mp h).2)

theorem omissions_size : omissions.length = 729 := by decide +kernel
theorem schedule : (List.range first).filter (fun j => !(waived j)) = List.range 114 ++ later :=
  by decide +kernel

theorem by_batches
    (h0 : Batch l issued 114 241)
    (h1 : Batch l issued 242 243)
    (h2 : Batch l issued 244 246)
    (h3 : Batch l issued 254 266)
    (h4 : Batch l issued 274 278)
    (h5 : Batch l issued 280 751)
    (h6 : Batch l issued 753 757)
    (h7 : Batch l issued 758 760)
    (h8 : Batch l issued 819 957)
    (h9 : Batch l issued 996 1031)
    (h10 : Batch l issued 1069 1127)
    (h11 : Batch l issued 1129 1135)
    (h12 : Batch l issued 1155 1174)
    (h13 : Batch l issued 1269 1298)
    (h14 : Batch l issued 1451 1523)
    (h15 : Batch l issued 1525 1530)
    (h16 : Batch l issued 1550 1571)
    (h17 : Batch l issued 1595 1629)
    (h18 : Batch l issued 1667 1723)
    (h19 : Batch l issued 1731 1737)
    (h20 : Batch l issued 1757 3633)
    (h21 : Batch l issued 3638 3647)
    (h22 : Batch l issued 3686 3792)
    (h23 : Batch l issued 3811 4149) :
    Signed l issued (trim (tailAt 106)) := by
  rw [remaining]
  have a := ((h0.signed.append h1.signed).append h2.signed).append h3.signed
  have b := (((a.append h4.signed).append h5.signed).append h6.signed).append h7.signed
  have c := (((b.append h8.signed).append h9.signed).append h10.signed).append h11.signed
  have d := (((c.append h12.signed).append h13.signed).append h14.signed).append h15.signed
  have e := (((d.append h16.signed).append h17.signed).append h18.signed).append h19.signed
  exact (((e.append h20.signed).append h21.signed).append h22.signed).append h23.signed

#print axioms sound
#print axioms assembled
#print axioms resume
#print axioms matching
#print axioms remaining
#print axioms after_114
#print axioms two_only
#print axioms no_overlap
#print axioms removed_eq
#print axioms removed_size
#print axioms none_left
#print axioms survivors_spec
#print axioms filter_later
#print axioms later_nodup
#print axioms later_iff
#print axioms removed_iff
#print axioms disjoint
#print axioms omissions_size
#print axioms schedule
#print axioms by_batches
end Erdos1020.Stamp.Dispatch.Rows
