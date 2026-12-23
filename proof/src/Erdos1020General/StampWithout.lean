import Erdos1020General.StampProgress

/-! Leave out every position of the issued queue whose piece is proved empty by
other means. One theorem serves any set of such pieces, and two sets combine by
`Empty.or`. The numbering of the queue does not change. -/

namespace Erdos1020.Stamp.Dispatch.Link
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim
variable {l : Atlas.Layouts} {ids : List ℕ} {i n : ℕ} {out out' : Region → Spot → Bool}

/-- Every selected piece holds no admissible state. -/
def Empty (out : Region → Spot → Bool) : Prop := ∀ z p, out z p = true → Pocket.Done z p

theorem Empty.or (h : Empty out) (k : Empty out') : Empty fun z p => out z p || out' z p :=
  fun z p e => (Bool.or_eq_true _ _ ▸ e).elim (h z p) (k z p)

/-- The test at the piece that the queue issues at position `i`. -/
def selected (out : Region → Spot → Bool) (i : ℕ) : Bool := out (issued i).region (issued i).spot

/-- What is left of a list of positions. -/
def without (out : Region → Spot → Bool) (ids : List ℕ) := ids.filter fun i => !(selected out i)

theorem without_spec : i ∈ without out ids ↔ i ∈ ids ∧ selected out i = false := by simp [without]

theorem without_size (out : Region → Spot → Bool) (ids : List ℕ) :
    (without out ids).length + (ids.filter (selected out)).length = ids.length :=
  partition_size ids (selected out)

/-- Removing two sets one after the other removes their union. -/
theorem without_twice (out out' : Region → Spot → Bool) (ids : List ℕ) :
    without out' (without out ids) = without (fun z p => out z p || out' z p) ids := by
  simp only [without,List.filter_filter,selected,Bool.not_or,Bool.and_comm]

/-- A list of positions which holds every piece that the exclusions `c` leave open. -/
def Reaches (c : Chart) (ids : List ℕ) : Prop :=
  ∀ z, z ≠ .high → ∀ p ∈ Credits.remaining c z, ∃ i ∈ ids, (issued i).address = (z,p)

theorem reaches_full : Reaches withLink (kept .full issued) := fun z hz _ hp => by
  obtain ⟨index,b⟩ := linked z hz
  exact locate .full b.1 b.2 hp

/-- Leave out the selected positions of any list that already suffices, whatever
exclusions made it shorter. -/
theorem assembled_over {c : Chart} (v : Proven c) (k : Reaches c ids) (h : Empty out)
    (a : Atlas.Correct l) (credits : Credits.Proofs)
    (s : Signed l issued (without out ids)) : AnalyticInput := by
  apply Credits.finish credits v
  intro z hz p hp
  cases e2 : out z p with
  | true => exact h z p e2
  | false =>
    obtain ⟨i,hi,e⟩ := k z hz p hp
    apply Receipt.done (l := l) _ a hz
    obtain ⟨ez,ep⟩ := Prod.mk.inj e
    rw [← ez,← ep]
    intro m r hm hr w
    exact s i (without_spec.mpr ⟨hi,by rw [selected,ez,ep]; exact e2⟩) hm hr w

/-- Signs at the selected positions can be left out of the final assembly. -/
theorem assembled_without (h : Empty out) (a : Atlas.Correct l) (c : Credits.Proofs)
    (s : Signed l issued (without out (kept .full issued))) : AnalyticInput :=
  assembled_over link_proved reaches_full h a c s

/-- Continue after `n` of the pending positions. -/
theorem without_after (h : Empty out) (n : ℕ) (a : Atlas.Correct l) (c : Credits.Proofs)
    (p : Prefix l 8) (q : Signed l issued three) (d : Signed l issued (without out (sliceAt 0 n)))
    (s : Signed l issued (without out (tailAt n))) : AnalyticInput := by
  apply assembled_without h a c
  intro i hi m r hm hr w
  obtain ⟨k,o⟩ := without_spec.mp hi
  by_cases u : i < 8
  · exact p i u k hm hr w
  by_cases f : i ∈ three
  · exact q i f hm hr w
  have g : i ∈ tailAt 0 := (pending_spec (by decide)).mpr ⟨Nat.le_of_not_lt u,k,f⟩
  rw [← slice_split 0 n,Nat.zero_add] at g
  rcases List.mem_append.mp g with c | c
  · exact d i (without_spec.mpr ⟨c,o⟩) hm hr w
  · exact s i (without_spec.mpr ⟨c,o⟩) hm hr w

#print axioms Empty.or
#print axioms without_twice
#print axioms reaches_full
#print axioms assembled_over
#print axioms assembled_without
#print axioms without_after
end Erdos1020.Stamp.Dispatch.Link
