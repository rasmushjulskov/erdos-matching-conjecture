import Erdos1020General.PencilLine
import Erdos1020General.PencilTile

/-! The seven arithmetic tests suffice, including reciprocal values on subdivision boundaries. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

theorem geometric_cover
    (checked0 : runRect 1 1 1 384 1 192 = true)
    (checked1 : runRect 1 1 3 384 1 192 = true)
    (checked2 : runRect 1 1 1 192 3 192 = true)
    (checked3 : runRect 1 1 1 192 3 96 = true)
    (checked4 : runRect 1 1 3 192 1 48 = true)
    (checked5 : runRect 1 1 3 96 1 96 = true)
    (checked6 : runRect 1 1 3 96 3 96 = true)
    {m r : ℕ} (hm : 24 ≤ m) (hr : 24 ≤ r) :
    Signs (exactInputs m r) := by
  obtain ⟨x₀,x₁⟩ := lt24 hm
  obtain ⟨y₀,y₁⟩ := lt24 hr
  rcases le_total (reciprocal m) (1/96) with a|a
  · rcases le_total (reciprocal r) (1/48) with b|b
    · rcases le_total (reciprocal r) (1/96) with c|c
      · rcases le_total (reciprocal m) (1/192) with d|d
        · apply on_tile hm hr checked0 (by decide) (by decide) <;>
            norm_num [inside,abs_le] <;> constructor <;> linarith
        apply on_tile hm hr checked1 (by decide) (by decide) <;>
          norm_num [inside,abs_le] <;> constructor <;> linarith
      apply on_tile hm hr checked2 (by decide) (by decide) <;>
        norm_num [inside,abs_le] <;> constructor <;> linarith
    apply on_tile hm hr checked3 (by decide) (by decide) <;>
      norm_num [inside,abs_le] <;> constructor <;> linarith
  rcases le_total (reciprocal m) (1/48) with b|b
  · apply on_tile hm hr checked4 (by decide) (by decide) <;>
      norm_num [inside,abs_le] <;> constructor <;> linarith
  rcases le_total (reciprocal r) (1/48) with c|c
  · apply on_tile hm hr checked5 (by decide) (by decide) <;>
      norm_num [inside,abs_le] <;> constructor <;> linarith
  apply on_tile hm hr checked6 (by decide) (by decide) <;>
    norm_num [inside,abs_le] <;> constructor <;> linarith

#print axioms geometric_cover
end Erdos1020.Slice.Traces.Pencil.Calc
