import Erdos1020General.DyadTheorem

/-! Assemble independent groups or individual byte proofs into one accepting
input of the original verifier. No uniqueness of parameter occurrences or
agreement between the certificates of different regions is required. -/

namespace Erdos1020.Dyad
open Erdos1020.Domains Slice.Traces.Moments

abbrev Payload := Region → Spot → ByteArray
abbrev Builder := Wire.Area → Region → Option Table

def runWith (build : Builder) (z : Region) (a : Wire.Area)
    (bytes : Spot → ByteArray) : Bool :=
  match build a z with
  | none => false
  | some t => (group z a).all fun p => (t.read p (bytes p)).passes

def verifyWith (build : Builder) (w : Payload) : Bool :=
  zones.all fun z => areas.all fun a => runWith build z a (w z)

def Success (build : Builder) : Prop :=
  ∀ z, z ≠ Region.high → ∀ a,
    ∃ t, build a z = some t ∧ ∀ p ∈ group z a, ∃ b, (t.read p b).passes = true

theorem run_setup (z : Region) (a : Wire.Area) (w : Spot → ByteArray) :
    runWith setup z a w = run z a w := by
  unfold runWith run
  generalize setup a z = t
  cases t <;> rfl

theorem standard (w : Payload) : verifyWith setup w = verify w := by
  simp only [verifyWith,verify,run_setup]
theorem original : Success setup ↔ Passed := Iff.rfl

theorem by_groups {build : Builder} {w : Payload} :
    verifyWith build w = true ↔
      ∀ z, z ≠ Region.high → ∀ a,
        ∃ t, build a z = some t ∧ ∀ p ∈ group z a, (t.read p (w z p)).passes = true := by
  constructor
  · intro ok z hz a
    have mem : z ∈ zones := by cases z <;> first | contradiction | simp [zones]
    have ar : a ∈ areas := by cases a <;> simp [areas]
    have e := List.all_eq_true.mp (List.all_eq_true.mp ok z mem) a ar
    unfold runWith at e
    split at e
    · contradiction
    rename_i t b
    exact ⟨t,b,List.all_eq_true.mp e⟩
  intro h
  refine List.all_eq_true.mpr fun z hz => List.all_eq_true.mpr fun a _ => ?_
  have ne : z ≠ .high := by rintro rfl; simp [zones] at hz
  obtain ⟨t,c,g⟩ := h z ne a
  simpa only [runWith,c,List.all_eq_true] using g

theorem Success.assemble {build : Builder} (s : Success build) :
    ∃ w, verifyWith build w = true := by
  classical
  have item (z : Region) (p : Spot) : ∃ b : ByteArray, z ≠ Region.high →
      p ∈ roster z → ∀ t, build p.area z = some t → (t.read p b).passes = true := by
    by_cases h : z ≠ Region.high ∧ p ∈ roster z
    · obtain ⟨t,c,g⟩ := s z h.1 p.area
      obtain ⟨b,e⟩ := g p (List.mem_filter.mpr ⟨h.2,by simp⟩)
      refine ⟨b,fun _ _ u f => ?_⟩
      obtain rfl := Option.some.inj (c.symm.trans f)
      exact e
    exact ⟨ByteArray.empty,fun i j => (h ⟨i,j⟩).elim⟩
  choose w hw using item
  refine ⟨w,by_groups.mpr fun z hz a => ?_⟩
  obtain ⟨t,c,_⟩ := s z hz a
  refine ⟨t,c,fun p hp => ?_⟩
  obtain ⟨h,e⟩ := List.mem_filter.mp hp
  have ea : p.area = a := of_decide_eq_true e
  exact hw z p hz h t (ea.symm ▸ c)

theorem success_iff (build : Builder) :
    Success build ↔ ∃ w, verifyWith build w = true := by
  refine ⟨Success.assemble,?_⟩
  rintro ⟨w,e⟩ z hz a
  obtain ⟨t,c,g⟩ := by_groups.mp e z hz a
  exact ⟨t,c,fun p hp => ⟨w z p,g p hp⟩⟩

theorem Passed.assemble (h : Passed) : ∃ w, verify w = true := by
  simpa only [standard] using (success_iff setup).mp h

theorem passed_iff : Passed ↔ ∃ w, verify w = true := by
  simpa only [standard,original] using success_iff setup

#print axioms standard
#print axioms by_groups
#print axioms Success.assemble
#print axioms Passed.assemble
#print axioms passed_iff
end Erdos1020.Dyad
