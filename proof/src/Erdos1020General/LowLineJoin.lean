import Erdos1020General.LowLineDone
import Erdos1020General.StampRowsQueue

/-! The low-region cut on top of the large, small, medium and matching-number-two
cuts. The conclusion is the matching theorem itself. Every number is an
original position of the issued list, and no premise asks for a sign at a
removed position. Written by `notes/chord/smooth/join.py`. -/

namespace Erdos1020.LowLine.LowLineJoin
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Stamp Stamp.Trim Stamp.Dispatch Stamp.Dispatch.Link
variable {i n : ℕ} {l : Atlas.Layouts}

/-- The positions left by the earlier cuts, without those on the low lines. -/
def trim (ids : List ℕ) := without LowLineDone.out (Rows.trim ids)

theorem trim_spec {ids : List ℕ} :
    i ∈ trim ids ↔ i ∈ Rows.trim ids ∧ selected LowLineDone.out i = false := without_spec

/-- The low cut and the cut at matching number two, as one exclusion. -/
theorem sound : Exclusion.Sound (fun z p => atTwo p || LowLineDone.out z p) :=
  Exclusion.Sound.either (g := LowLineDone.out) Rows.sound fun z _ p h => LowLineDone.empty z p h

theorem kept_mem {ids : List ℕ} :
    i ∈ Exclusion.keptBy (fun z p => atTwo p || LowLineDone.out z p) ids ↔ i ∈ trim ids := by
  rw [Exclusion.keptBy_spec,trim_spec,Rows.trim_spec,and_assoc]
  simp only [Exclusion.hit,selected,slotTwo,Bool.or_eq_false_iff]

/-- All cuts test one position at a time. -/
def keep (i : ℕ) : Bool :=
  !(Cutoff.dropped i) && !(Small.dropped i) && !(Wide.dropped i) && !(Bands.dropped i) &&
    !(slotTwo i) && !(selected LowLineDone.out i)

theorem trim_iff {ids : List ℕ} : i ∈ trim ids ↔ i ∈ ids ∧ keep i = true := by
  simp only [trim_spec,Rows.trim_spec,Bands.trim_spec,Wide.trim_spec,Small.trim_spec,
    Cutoff.trim_spec,keep,Bool.and_eq_true,Bool.not_eq_true',and_assoc]

theorem assembled (a : Atlas.Correct l) (c : Credits.Proofs)
    (s : Signed l issued (trim (kept .full issued))) : AnalyticInput :=
  Exclusion.assembled sound a c fun i h => s i (kept_mem.mp h)

/-- Continue after the first `n` pending positions. Neither premise on signs contains a removed position. -/
theorem resume (n : ℕ) (a : Atlas.Correct l) (c : Credits.Proofs)
    (eight : Prefix l 8) (pilots : Signed l issued three) (done : Signed l issued (trim (sliceAt 0 n)))
    (s : Signed l issued (trim (tailAt n))) : AnalyticInput := by
  apply assembled a c
  intro i hi m r hm hr w
  obtain ⟨u,k⟩ := trim_iff.mp hi
  by_cases h : i < 8
  · exact eight i h u hm hr w
  by_cases t : i ∈ three
  · exact pilots i t hm hr w
  have p : i ∈ tailAt 0 := (pending_spec (by decide)).mpr ⟨Nat.le_of_not_lt h,u,t⟩
  rw [← slice_split 0 n,Nat.zero_add,List.mem_append] at p
  rcases p with p|p
  · exact done i (trim_iff.mpr ⟨p,k⟩) hm hr w
  · exact s i (trim_iff.mpr ⟨p,k⟩) hm hr w

/-- The proofs of the earlier joint cut serve as they are. -/
theorem of_bands (h : Bands.Short l 0 n) : Signed l issued (trim (sliceAt 0 n)) :=
  fun i hi => h i (Rows.trim_spec.mp (trim_spec.mp hi).1).1

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

/-- The positions left after the proof through slot 113. -/
def later : List ℕ :=
  List.range' 114 109 ++
  List.range' 235 6 ++
  List.range' 242 1 ++
  List.range' 244 2 ++
  List.range' 254 12 ++
  List.range' 274 4 ++
  List.range' 653 98 ++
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
  List.range' 1757 1672 ++
  List.range' 3594 39 ++
  List.range' 3638 9 ++
  List.range' 3686 106 ++
  List.range' 3811 65 ++
  List.range' 3952 197

theorem remaining : trim (tailAt 106) = later := by
  rw [trim,Rows.remaining]
  decide +kernel
theorem left : later.length = 2805 := by decide +kernel
theorem from_114 : later.all (fun i => Nat.ble 114 i) = true := by decide +kernel

/-- The matching theorem from the signs through slot 113 and those at the 2805 positions left. -/
theorem matching (a : Atlas.Correct l) (c : Credits.Proofs)
    (eight : Prefix l 8) (pilots : Signed l issued three) (done : Bands.Short l 0 106)
    (s : Signed l issued later) : Problem :=
  (resume 106 a c eight pilots (of_bands done) (by rw [remaining]; exact s)).problem

#print axioms sound
#print axioms trim_iff
#print axioms assembled
#print axioms resume
#print axioms remaining
#print axioms left
#print axioms from_114
#print axioms matching
end Erdos1020.LowLine.LowLineJoin
