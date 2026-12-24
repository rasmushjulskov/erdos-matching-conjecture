import Erdos1020General.StampWideSegments
import Erdos1020General.StampPeakQueue

/-! The queue after both small-region exclusions. All numbers identify
original issued slots. In particular slot 280 still has number 280. -/
namespace Erdos1020.Stamp.Dispatch.Wide
open Link
variable {l : Atlas.Layouts}

def waived (i : ℕ) := Cutoff.waived i || Small.dropped i || dropped i
def omissions := (List.range first).filter waived
def schedule := ((Cutoff.schedule.filter fun i => !(Small.dropped i)).filter fun i => !(dropped i))

theorem schedule_spec (i : ℕ) :
    i ∈ schedule ↔ i < first ∧ i ∈ trim (kept .full issued) := by
  simp [schedule, Cutoff.schedule_spec, trim_spec, Small.trim_spec, and_assoc]
  exact fun _ _ => and_comm

/-- Exactly the residual arguments after applying the proof through slot 113. -/
def later : List ℕ :=
  List.range' 114 127 ++ List.range' 242 1 ++ List.range' 244 2 ++ List.range' 254 12 ++
  List.range' 274 4 ++ List.range' 280 677 ++ List.range' 963 2829 ++ List.range' 3811 338

/-- The 29 large crossings and the six small crossings at the final thresholds. -/
def crossings : List ℕ :=
  [264,265,276,277,852,858,859,867,870,871,872,873,953,954,955,956,
   3374,3375,3376,3377,3378,3379,3380,3393,3394,3395,3396,3397,3398,3399,
   3400,3401,3402,3403,3404]

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem omissions_eq : omissions =
    [241,243,246,247,248,249,250,251,252,253] ++ List.range' 266 8 ++
    [278,279] ++ List.range' 957 6 ++ List.range' 3792 19 ++ List.range' 4149 125 := by
  decide +kernel

theorem omissions_size : omissions.length = 170 := by rw [omissions_eq]; simp
theorem kept_eq : (List.range first).filter (fun i => !(waived i)) = schedule := by
  decide +kernel
theorem schedule_eq : schedule = List.range 114 ++ later := by decide +kernel
theorem schedule_size : schedule.length = 4104 := by rw [schedule_eq]; simp [later]
theorem window_size : (schedule.filter fun i => decide (8 ≤ i ∧ i < 280)).length = 252 := by
  decide +kernel
theorem keep_crossings : crossings.all (fun i => !(waived i)) = true := by decide +kernel

theorem schedule_nodup : schedule.Nodup := by
  rw [← kept_eq]
  exact List.Nodup.sublist List.filter_sublist List.nodup_range

theorem later_nodup : later.Nodup := by
  have h := schedule_nodup
  rw [schedule_eq] at h
  exact (List.nodup_append.mp h).2.1

theorem later_iff {i : ℕ} : i ∈ later ↔ 114 ≤ i ∧ i < first ∧ waived i = false := by
  have hs : i ∈ schedule ↔ i < first ∧ waived i = false := by
    rw [← kept_eq]
    simp
  rw [schedule_eq, List.mem_append, List.mem_range] at hs
  constructor
  · intro hi
    have nd := schedule_nodup
    rw [schedule_eq] at nd
    refine ⟨le_of_not_gt (fun h => ?_),hs.mp (.inr hi)⟩
    exact (List.nodup_append.mp nd).2.2 i (List.mem_range.mpr h) i hi rfl
  · rintro ⟨h,h'⟩
    exact (hs.mpr h').resolve_left (not_lt.mpr h)

theorem crossing_mem {i : ℕ} (h : i ∈ crossings) : i ∈ later := by
  have bounds : crossings.all (fun j => decide (114 ≤ j ∧ j < first)) = true := by
    decide +kernel
  obtain ⟨lo,hi⟩ := of_decide_eq_true (List.all_eq_true.mp bounds i h)
  have keep : (!(waived i)) = true := List.all_eq_true.mp keep_crossings i h
  exact later_iff.mpr ⟨lo,hi,by simpa using keep⟩

theorem after_first : (Small.trim (tailAt 106)).length = 4017 := by decide +kernel
theorem remaining : trim (tailAt 106) = later := by decide +kernel
theorem after_114 : (trim (tailAt 106)).length = 3990 := by rw [remaining]; simp [later]

theorem by_batches (a : Batch l issued 114 241) (b : Batch l issued 242 243)
    (c : Batch l issued 244 246) (d : Batch l issued 254 266)
    (e : Batch l issued 274 278) (f : Batch l issued 280 957)
    (g : Batch l issued 963 3792) (h : Batch l issued 3811 4149) :
    Signed l issued (trim (tailAt 106)) := by
  rw [remaining]
  exact ((((((a.signed.append b.signed).append c.signed).append d.signed).append
    e.signed).append f.signed).append g.signed).append h.signed

#print axioms schedule_spec
#print axioms omissions_eq
#print axioms omissions_size
#print axioms kept_eq
#print axioms schedule_eq
#print axioms schedule_size
#print axioms window_size
#print axioms keep_crossings
#print axioms schedule_nodup
#print axioms later_nodup
#print axioms later_iff
#print axioms crossing_mem
#print axioms after_first
#print axioms remaining
#print axioms after_114
#print axioms by_batches
end Erdos1020.Stamp.Dispatch.Wide
