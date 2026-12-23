import Erdos1020General.StampPeakClosed
import Erdos1020General.StampProgress

/-! The issued slots discharged by the large-region exclusion. Each slot is
an original index in the list of 4,609, read from its address and region. No slot
is renumbered, and the numerical statement at an omitted slot is not
asserted. -/

namespace Erdos1020.Stamp.Dispatch.Cutoff
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim Link
variable {i a n d : ℕ} {l : Atlas.Layouts} {z : Region} {p : Spot}

def out : Region → Spot → Bool
  | .large, p => !(retain withBoth .large p)
  | _, _ => false

def dropped (i : ℕ) : Bool := out (issued i).region (issued i).spot

/-- Keep the order of the supplied indices. -/
def trim (ids : List ℕ) := ids.filter fun i => !(dropped i)

theorem trim_spec {ids : List ℕ} : i ∈ trim ids ↔ i ∈ ids ∧ dropped i = false := by
  simp [trim]

theorem needed (hp : p ∈ Credits.remaining withBoth z) :
    p ∈ Credits.remaining withLink z ∧ out z p = false := by
  obtain ⟨h,n⟩ := List.mem_filter.mp hp
  obtain ⟨u,v⟩ := List.mem_filter.mp h
  have k : retain withLink z p = true := by
    cases z with
    | large => rfl
    | _ => exact v
  refine ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨u,k⟩,n⟩,?_⟩
  cases z <;> simp [out,v]

/-- The proofs at the retained slots are enough. -/
theorem assembled (a : Atlas.Correct l) (h : Credits.Proofs)
    (s : Signed l issued (trim (kept .full issued))) : AnalyticInput := by
  apply Credits.finish h both_proved
  intro z hz p hp
  obtain ⟨prior,left⟩ := needed hp
  obtain ⟨index,b⟩ := linked z hz
  obtain ⟨i,hi,e⟩ := locate .full b.1 b.2 prior
  apply Receipt.done (l := l) _ a hz
  obtain ⟨ez,ep⟩ := Prod.mk.inj e
  have v : dropped i = false := by
    change out (issued i).region (issued i).spot = false
    rw [ez,ep]
    exact left
  rw [← ez,← ep]
  intro m r hm hr w
  exact s i (trim_spec.mpr ⟨hi,v⟩) hm hr w

/-- A segment of the current remaining list with proofs only at the slots
still needed. Its bounds count positions in that unchanged list. -/
def Short (l : Atlas.Layouts) (a n : ℕ) : Prop := Signed l issued (trim (sliceAt a n))

theorem Short.of (h : Segment l a n) : Short l a n := by
  intro i hi m r hm hr w
  exact h i (trim_spec.mp hi).1 hm hr w

theorem Short.join (h : Short l a n) (k : Short l (a+n) d) : Short l a (n+d) := by
  unfold Short trim
  rw [slice_add,List.filter_append]
  exact Signed.append h k

/-- Continue after any initial segment of the current remaining list. The
large slots need no signs, in the segment or beyond it. -/
theorem resume (a : Atlas.Correct l) (c : Credits.Proofs)
    (eight : Prefix l 8) (pilots : Signed l issued three) (done : Short l 0 n)
    (s : Signed l issued (trim (tailAt n))) : AnalyticInput := by
  apply assembled a c
  intro i hi m r hm hr w
  obtain ⟨u,v⟩ := trim_spec.mp hi
  by_cases h : i < 8
  · exact eight i h u hm hr w
  by_cases t : i ∈ three
  · exact pilots i t hm hr w
  have k : i ∈ tailAt 0 := (pending_spec (by decide)).mpr ⟨Nat.le_of_not_lt h,u,t⟩
  rw [← slice_split 0 n,Nat.zero_add,List.mem_append] at k
  rcases k with k|k
  · exact done i (trim_spec.mpr ⟨k,v⟩) hm hr w
  exact s i (trim_spec.mpr ⟨k,v⟩) hm hr w

/-- The original indices, in the order of the remaining list. -/
def slots : List ℕ :=
  [266, 267, 268, 269, 270, 271, 272, 273, 4149, 4150, 4151, 4152, 4153, 4154, 4155, 4156,
   4157, 4158, 4159, 4160, 4161, 4162, 4163, 4164, 4165, 4166, 4167, 4168, 4169, 4170, 4171,
   4172, 4173, 4174, 4175, 4176, 4177, 4178, 4179, 4180, 4181, 4182, 4183, 4184, 4185, 4186,
   4187, 4188, 4189, 4190, 4191, 4192, 4193, 4194, 4195, 4196, 4197, 4198, 4199, 4200, 4201,
   4202, 4203, 4204, 4205, 4206, 4207, 4208, 4209, 4210, 4211, 4212, 4213, 4214, 4215, 4216,
   4217, 4218, 4219, 4220, 4221, 4222, 4223, 4224, 4225, 4226, 4227, 4228, 4229, 4230, 4231,
   4232, 4233, 4234, 4235, 4236, 4237, 4238, 4239, 4240, 4241, 4242, 4243, 4244, 4245, 4246,
   4247, 4248, 4249, 4250, 4251, 4252, 4253, 4254, 4255, 4256, 4257, 4258, 4259, 4260, 4261,
   4262, 4263, 4264, 4265, 4266, 4267, 4268, 4269, 4270, 4271, 4272, 4273, 4279, 4282, 4285,
   4288, 4291, 4293, 4295, 4303, 4304, 4309, 4310, 4311, 4312, 4317, 4319, 4321, 4325, 4337,
   4338, 4345, 4349, 4350, 4355, 4359, 4372, 4374, 4378, 4379, 4383, 4396, 4397, 4402, 4404,
   4410, 4415, 4419, 4423, 4426, 4431, 4432, 4433, 4435, 4437, 4441, 4442, 4444, 4448, 4457,
   4458, 4464, 4467, 4468, 4472, 4475, 4481, 4482, 4483, 4484, 4485, 4488, 4501, 4503, 4512,
   4513, 4514, 4517, 4519, 4521, 4523, 4524, 4525, 4528, 4530, 4533, 4536, 4541, 4554, 4560,
   4565, 4567, 4569, 4572, 4576, 4580, 4582, 4587, 4588, 4595, 4597, 4601, 4602, 4605, 4606,
   4608]

theorem slots_size : slots.length = 227 := by decide +kernel
theorem slots_scheduled : (slots.filter fun i => decide (i < first)).length = 133 := by
  decide +kernel

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem all_slots : (List.range length).filter dropped = slots := by decide +kernel
theorem open_slots : (tailAt 40).filter dropped = slots := by decide +kernel
theorem extra_slots : (extra.filter dropped).length = 94 := by decide +kernel
theorem corners : (slots.filter fun i => match (issued i).spot with
    | .corner .. => true | _ => false).length = 64 := by decide +kernel
theorem points : (slots.filter fun i => match (issued i).spot with
    | .fixed .. => true | _ => false).length = 8 := by decide +kernel

theorem open_size : (trim (tailAt 40)).length = 4149 := by
  have v := partition_size (tailAt 40) dropped
  rw [open_slots,slots_size,tail_size] at v
  unfold trim
  omega

theorem open_extra : (trim extra).length = 66 := by
  have v := partition_size extra dropped
  rw [extra_slots,Link.extra_size] at v
  unfold trim
  omega

#print axioms needed
#print axioms assembled
#print axioms Short.of
#print axioms Short.join
#print axioms resume
#print axioms all_slots
#print axioms open_slots
#print axioms extra_slots
#print axioms corners
#print axioms points
#print axioms open_size
#print axioms open_extra
end Erdos1020.Stamp.Dispatch.Cutoff
