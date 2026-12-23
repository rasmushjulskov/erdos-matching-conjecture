import Erdos1020General.StampSmallWide
import Erdos1020General.StampSmallSlots

/-! The issued slots discharged by the wider small-region exclusion, on top of
the large-region one and the first small-region one. Each slot is an original index in the list of 4,609. No slot
is renumbered, and the numerical statement at an omitted slot is not
asserted. -/

namespace Erdos1020.Stamp.Dispatch.Wide
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim Link
variable {i a n d : ℕ} {l : Atlas.Layouts} {z : Region} {p : Spot}

def out : Region → Spot → Bool
  | .small, p => !(retain withWide .small p)
  | _, _ => false

def dropped (i : ℕ) : Bool := out (issued i).region (issued i).spot

/-- Omit the slots of the earlier cuts and then the new ones, in the supplied order. -/
def trim (ids : List ℕ) := (Small.trim ids).filter fun i => !(dropped i)

theorem trim_spec {ids : List ℕ} :
    i ∈ trim ids ↔ i ∈ Small.trim ids ∧ dropped i = false := by
  simp [trim]

theorem needed (hp : p ∈ Credits.remaining withWide z) :
    p ∈ Credits.remaining withSmall z ∧ out z p = false := by
  obtain ⟨h,n⟩ := List.mem_filter.mp hp
  obtain ⟨u,v⟩ := List.mem_filter.mp h
  have k : retain withSmall z p = true := by
    cases z with
    | small =>
      simp only [retain,withWide,List.any_cons,List.any_nil,Bool.or_false,Bool.not_or,
        Bool.and_eq_true] at v
      simp only [retain,withSmall,List.any_cons,List.any_nil,Bool.or_false,Bool.not_or,
        Bool.and_eq_true]
      exact ⟨v.1,v.2.1⟩
    | _ => exact v
  refine ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨u,k⟩,n⟩,?_⟩
  cases z <;> simp [out,v]

/-- The proofs at the retained slots are enough. -/
theorem assembled (a : Atlas.Correct l) (h : Credits.Proofs)
    (s : Signed l issued (trim (kept .full issued))) : AnalyticInput := by
  apply Credits.finish h wide_proved
  intro z hz p hp
  obtain ⟨now,wide⟩ := needed hp
  obtain ⟨before,small⟩ := Small.needed now
  obtain ⟨prior,large⟩ := Cutoff.needed before
  obtain ⟨index,b⟩ := linked z hz
  obtain ⟨i,hi,e⟩ := locate .full b.1 b.2 prior
  apply Receipt.done (l := l) _ a hz
  obtain ⟨ez,ep⟩ := Prod.mk.inj e
  have v : Cutoff.dropped i = false := by
    change Cutoff.out (issued i).region (issued i).spot = false
    rw [ez,ep]
    exact large
  have w : Small.dropped i = false := by
    change Small.out (issued i).region (issued i).spot = false
    rw [ez,ep]
    exact small
  have x : dropped i = false := by
    change out (issued i).region (issued i).spot = false
    rw [ez,ep]
    exact wide
  rw [← ez,← ep]
  intro m r hm hr c
  exact s i (trim_spec.mpr ⟨Small.trim_spec.mpr ⟨Cutoff.trim_spec.mpr ⟨hi,v⟩,w⟩,x⟩) hm hr c

/-- A segment of the present remaining list with proofs only at the slots
still needed. Its bounds count positions in that unchanged list. -/
def Short (l : Atlas.Layouts) (a n : ℕ) : Prop := Signed l issued (trim (sliceAt a n))

theorem Short.of_small (h : Small.Short l a n) : Short l a n := by
  intro i hi m r hm hr w
  exact h i (trim_spec.mp hi).1 hm hr w

theorem Short.of (h : Segment l a n) : Short l a n := Short.of_small (Small.Short.of h)

theorem Short.join (h : Short l a n) (k : Short l (a+n) d) : Short l a (n+d) := by
  unfold Short trim Small.trim Cutoff.trim
  rw [slice_add,List.filter_append,List.filter_append,List.filter_append]
  exact Signed.append h k

/-- Continue after any initial segment of the present remaining list. The
omitted slots need no signs, in the segment or beyond it. -/
theorem resume (a : Atlas.Correct l) (c : Credits.Proofs)
    (eight : Prefix l 8) (pilots : Signed l issued three) (done : Short l 0 n)
    (s : Signed l issued (trim (tailAt n))) : AnalyticInput := by
  apply assembled a c
  intro i hi m r hm hr w
  obtain ⟨u,wide⟩ := trim_spec.mp hi
  obtain ⟨u,small⟩ := Small.trim_spec.mp u
  obtain ⟨u,large⟩ := Cutoff.trim_spec.mp u
  have back {ids : List ℕ} (k : i ∈ ids) : i ∈ trim ids :=
    trim_spec.mpr ⟨Small.trim_spec.mpr ⟨Cutoff.trim_spec.mpr ⟨k,large⟩,small⟩,wide⟩
  by_cases h : i < 8
  · exact eight i h u hm hr w
  by_cases t : i ∈ three
  · exact pilots i t hm hr w
  have k : i ∈ tailAt 0 := (pending_spec (by decide)).mpr ⟨Nat.le_of_not_lt h,u,t⟩
  rw [← slice_split 0 n,Nat.zero_add,List.mem_append] at k
  rcases k with k|k
  · exact done i (back k) hm hr w
  exact s i (back k) hm hr w

/-- The matching theorem from the signs at the retained slots. -/
theorem matching (a : Atlas.Correct l) (c : Credits.Proofs)
    (eight : Prefix l 8) (pilots : Signed l issued three) (done : Short l 0 n)
    (s : Signed l issued (trim (tailAt n))) : Problem :=
  (resume a c eight pilots done s).problem

#print axioms needed
#print axioms assembled
#print axioms Short.of_small
#print axioms Short.of
#print axioms Short.join
#print axioms resume
#print axioms matching
end Erdos1020.Stamp.Dispatch.Wide
