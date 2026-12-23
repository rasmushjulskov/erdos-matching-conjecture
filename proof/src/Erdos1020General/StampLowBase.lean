import Erdos1020General.LowLineJoin

/-! The 41 lines allow a shorter application of exactly the same cut.
The first 50 issued slots and all three historical credits have direct
coverage. This changes neither the outstanding list nor its numbering. -/
namespace Erdos1020.Stamp.Dispatch.LowBase
open Link Slice Erdos1020.LowLine

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

/-- The horizontal strip has m ≥ 529. The vertical strip has m = 4.
The medium rectangle has 55 ≤ m ≤ 57 and rank 27. -/
theorem credits : Credits.Proofs := by
  refine ⟨?_, ?_, ?_⟩
  · exact Exclusion.of_chart Trim.bands_proved .low (by intro h; cases h)
      Credits.row (by decide +kernel)
  · exact LowLineDone.empty .low Credits.rank (by decide +kernel)
  · exact Exclusion.of_chart Trim.bands_proved .medium (by intro h; cases h)
      Credits.tight (by decide +kernel)

theorem early : LowLineJoin.trim (List.range 114) = List.range' 50 64 := by
  decide +kernel

theorem tail : tailAt 106 = pending 114 := by decide +kernel

theorem assemble {l : Atlas.Layouts} (a : Atlas.Correct l) (points : Batch l issued 50 114)
    (pilots : Signed l issued three) (rest : Signed l issued LowLineJoin.later) :
    AnalyticInput := by
  apply LowLineJoin.assembled a credits
  intro i hi m r hm hr e
  obtain ⟨old,keep⟩ := LowLineJoin.trim_iff.mp hi
  by_cases h : i < 114
  · have mem : i ∈ LowLineJoin.trim (List.range 114) :=
      LowLineJoin.trim_iff.mpr ⟨List.mem_range.mpr h,keep⟩
    rw [early,List.mem_range'_1] at mem
    exact points i (by omega) h hm hr e
  by_cases p : i ∈ three
  · exact pilots i p hm hr e
  have ht : i ∈ tailAt 106 := by
    rw [tail]
    exact (pending_spec (by decide)).mpr ⟨Nat.le_of_not_gt h,old,p⟩
  have hit : i ∈ LowLineJoin.later := by
    rw [← LowLineJoin.remaining]
    exact LowLineJoin.trim_iff.mpr ⟨ht,keep⟩
  exact rest i hit hm hr e

#print axioms credits
#print axioms early
#print axioms tail
#print axioms assemble
end Erdos1020.Stamp.Dispatch.LowBase
