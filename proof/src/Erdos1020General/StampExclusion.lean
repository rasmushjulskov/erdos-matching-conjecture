import Erdos1020General.StampWideQueue
import Erdos1020General.StampSmallMidList

/-! Extend the combined queue by proving entire domains independently.
A second chart need not contain the bands of the first one. Each new
omission must supply Done for the actual region and spot. -/
namespace Erdos1020.Stamp.Dispatch.Exclusion
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket Trim Link

abbrev Rule := Region → Spot → Bool

def Sound (f : Rule) : Prop :=
  ∀ z, z ≠ Region.high → ∀ p, f z p = true → Done z p

variable {i n : ℕ} {l : Atlas.Layouts} {f g : Rule}

theorem Sound.either (a : Sound f) (b : Sound g) :
    Sound (fun z p => f z p || g z p) := by
  intro z hz p h
  rw [Bool.or_eq_true] at h
  exact h.elim (a z hz p) (b z hz p)

theorem Sound.restrict (a : Sound f) (test : Rule) :
    Sound (fun z p => test z p && f z p) := by
  intro z hz p h
  rw [Bool.and_eq_true] at h
  exact a z hz p h.2

/-- Only use a band when it contains every parameter of the spot. -/
theorem of_chart {c : Chart} (a : Proven c) : Sound (fun z p => !(retain c z p)) := by
  intro z hz p h
  have inside : (c z).any (fun b => b.covers p) = true := by
    simpa only [retain, Bool.not_not] using h
  obtain ⟨d,hd,e⟩ := List.any_eq_true.mp inside
  intro m r hm hr w
  exact a z hz d hd hm hr (Band.covers_at w e)

def hit (f : Rule) (i : ℕ) := f (issued i).region (issued i).spot
def keptBy (f : Rule) (ids : List ℕ) :=
  (Bands.trim ids).filter fun i => !(hit f i)

theorem keptBy_spec {ids : List ℕ} :
    i ∈ keptBy f ids ↔ i ∈ Bands.trim ids ∧ hit f i = false := by simp [keptBy]

/-- The proofs at the positions kept by all cuts are enough. -/
theorem assembled (hf : Sound f) (a : Atlas.Correct l) (h : Credits.Proofs)
    (s : Signed l issued (keptBy f (kept .full issued))) : AnalyticInput := by
  apply Credits.finish h bands_proved
  intro z hz p hp
  cases e2 : f z p with
  | true => exact hf z hz p e2
  | false =>
    obtain ⟨priorWide,medium⟩ := Bands.needed hp
    obtain ⟨now,wide⟩ := Wide.needed priorWide
    obtain ⟨before,small⟩ := Small.needed now
    obtain ⟨prior,large⟩ := Cutoff.needed before
    obtain ⟨index,b⟩ := linked z hz
    obtain ⟨i,hi,e⟩ := locate .full b.1 b.2 prior
    apply Receipt.done (l := l) _ a hz
    obtain ⟨ez,ep⟩ := Prod.mk.inj e
    have v : Cutoff.dropped i = false := by
      change Cutoff.out (issued i).region (issued i).spot = false
      rw [ez,ep]; exact large
    have w : Small.dropped i = false := by
      change Small.out (issued i).region (issued i).spot = false
      rw [ez,ep]; exact small
    have x : Wide.dropped i = false := by
      change Wide.out (issued i).region (issued i).spot = false
      rw [ez,ep]; exact wide
    have t : Bands.dropped i = false := by
      change Bands.out (issued i).region (issued i).spot = false
      rw [ez,ep]; exact medium
    have y : hit f i = false := by rw [hit,ez,ep]; exact e2
    rw [← ez,← ep]
    intro m r hm hr c
    exact s i (keptBy_spec.mpr ⟨Bands.trim_spec.mpr ⟨Wide.trim_spec.mpr
      ⟨Small.trim_spec.mpr
      ⟨Cutoff.trim_spec.mpr ⟨hi,v⟩,w⟩,x⟩,t⟩,y⟩) hm hr c

/-- Continue after any initial segment that is already proved for the combined chart. -/
theorem resume (hf : Sound f) (a : Atlas.Correct l) (c : Credits.Proofs)
    (eight : Prefix l 8) (pilots : Signed l issued three) (done : Bands.Short l 0 n)
    (s : Signed l issued (keptBy f (tailAt n))) : AnalyticInput := by
  apply assembled hf a c
  intro i hi m r hm hr w
  obtain ⟨u,extra⟩ := keptBy_spec.mp hi
  obtain ⟨u,medium⟩ := Bands.trim_spec.mp u
  obtain ⟨u,wide⟩ := Wide.trim_spec.mp u
  obtain ⟨u,small⟩ := Small.trim_spec.mp u
  obtain ⟨u,large⟩ := Cutoff.trim_spec.mp u
  have back {ids : List ℕ} (k : i ∈ ids) : i ∈ Bands.trim ids :=
    Bands.trim_spec.mpr ⟨Wide.trim_spec.mpr
      ⟨Small.trim_spec.mpr ⟨Cutoff.trim_spec.mpr ⟨k,large⟩,small⟩,wide⟩,medium⟩
  by_cases h : i < 8
  · exact eight i h u hm hr w
  by_cases t : i ∈ three
  · exact pilots i t hm hr w
  have k : i ∈ tailAt 0 := (pending_spec (by decide)).mpr ⟨Nat.le_of_not_lt h,u,t⟩
  rw [← slice_split 0 n,Nat.zero_add,List.mem_append] at k
  rcases k with k|k
  · exact done i (back k) hm hr w
  exact s i (keptBy_spec.mpr ⟨back k,extra⟩) hm hr w

#print axioms Sound.either
#print axioms Sound.restrict
#print axioms of_chart
#print axioms keptBy_spec
#print axioms assembled
#print axioms resume
end Erdos1020.Stamp.Dispatch.Exclusion
