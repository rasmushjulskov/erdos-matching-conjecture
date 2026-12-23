import Erdos1020General.LinkPriceDifference

/-! No change in slot numbers. The incremental rule skips only the
difference between the paper baseline and the new middle bound. -/

namespace Erdos1020.Stamp.Dispatch.Link
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim

inductive Mode where
  | delta
  | full

def skip (c : Mode) : Region → Spot → Bool
  | .middle, p =>
    match c with
    | .delta => !(retain withLink .middle p) && retain beforeLink .middle p
    | .full => !(retain withLink .middle p)
  | _, _ => false

variable {z : Region} {p : Spot}

theorem delta_iff (hp : p ∈ pieces withRank z) :
    skip .delta z p = true ↔ z = .middle ∧ p ∈ linkAdded := by
  rw [← link_difference]
  by_cases h : z = .middle
  · subst z
    simp only [skip,linkDelta,List.mem_filter,hp,true_and]
    cases hb : retain beforeLink .middle p <;> cases hl : retain withLink .middle p <;> simp
  have r : retain withLink z p = retain withRank z p := by
    cases z <;> first | rfl | contradiction
  have g : skip .delta z p = false := by cases z <;> first | rfl | contradiction
  simp [linkDelta,hp,g,r,(List.mem_filter.mp hp).2]

theorem full_iff (hp : p ∈ pieces withRank z) :
    skip .full z p = true ↔ p ∉ pieces withLink z := by
  obtain ⟨u,v⟩ := List.mem_filter.mp hp
  by_cases h : z = .middle
  · subst z
    simp [skip,pieces,u]
  have r : retain withLink z p = retain withRank z p := by
    cases z <;> first | rfl | contradiction
  have g : skip .full z p = false := by cases z <;> first | rfl | contradiction
  simp [pieces,r,v,g,u]

theorem needed (c : Mode) (hp : p ∈ Credits.remaining withLink z) :
    p ∈ Credits.remaining withRank z ∧ skip c z p = false := by
  obtain ⟨h,n⟩ := List.mem_filter.mp hp
  obtain ⟨u,v⟩ := List.mem_filter.mp h
  have k : retain withRank z p = true := by
    cases z with
    | middle => rfl
    | _ => exact v
  refine ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨u,k⟩,n⟩,?_⟩
  cases z <;> cases c <;> simp [skip,v]

theorem partition_size (xs : List ℕ) (f : ℕ → Bool) :
    (xs.filter fun i => !(f i)).length + (xs.filter f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : f i <;> simp [h] <;> omega

#print axioms delta_iff
#print axioms full_iff
#print axioms needed
#print axioms partition_size
end Erdos1020.Stamp.Dispatch.Link
