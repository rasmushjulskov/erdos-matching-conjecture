import Erdos1020General.StampPeakSlots

/-! Scheduling in the original order, including the first 48 slots already
applied. The predicate is computed on issued addresses, without consulting
a table of worker status or trusting an external list. -/
namespace Erdos1020.Stamp.Dispatch.Cutoff
open Link

def waived (i : ℕ) := skipped .full issued i || dropped i
def omissions := (List.range first).filter waived
def schedule := (List.range first).filter fun i => !(waived i)

theorem schedule_spec (i : ℕ) :
    i ∈ schedule ↔ i < first ∧ i ∈ trim (kept .full issued) := by
  simp only [schedule,waived,trim_spec,kept,List.mem_filter,List.mem_range]
  have h : first ≤ length := by decide
  cases hs : skipped .full issued i <;> cases hd : dropped i <;> simp
  omega

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem omissions_eq : omissions =
    [241,243,246,247,248,249,250,251,252,253] ++
    List.range' 266 8 ++ List.range' 4149 125 := by decide +kernel

theorem schedule_size : schedule.length = 4131 := by
  have v : schedule.length + omissions.length = first :=
    (partition_size (List.range first) waived).trans List.length_range
  have e : omissions.length = 143 := by rw [omissions_eq]; decide
  rw [e,first] at v
  omega

/-- These original positions have parameters on both sides of 96.
Their identification as crossing cases is checked from the witness headers. -/
def crossing : List ℕ :=
  [264,265,852,858,859,867,870,871,872,873,3374,3375,3376,3377,3378,
   3379,3380,3393,3394,3395,3396,3397,3398,3399,3400,3401,3402,3403,3404]

theorem keep_crossing : crossing.all (fun i => !(waived i)) = true := by decide +kernel

theorem additional_eq : trim extra =
  [4275,4277,4280,4281,4292,4296,4299,4305,4316,4318,4324,4326,
   4328,4329,4331,4332,4333,4336,4342,4348,4353,4356,4364,4365,
   4384,4387,4390,4392,4395,4398,4399,4407,4411,4412,4413,4421,
   4424,4425,4427,4450,4451,4453,4469,4470,4486,4506,4507,4508,
   4511,4518,4527,4534,4538,4539,4540,4542,4566,4570,4577,4578,
   4585,4586,4589,4600,4604,4607] := by decide +kernel

#print axioms schedule_spec
#print axioms omissions_eq
#print axioms schedule_size
#print axioms keep_crossing
#print axioms additional_eq
end Erdos1020.Stamp.Dispatch.Cutoff
