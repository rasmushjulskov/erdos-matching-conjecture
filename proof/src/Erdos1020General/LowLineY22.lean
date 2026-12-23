import Erdos1020General.LowLineY22Block
import Erdos1020General.LowLineY22Coef
import Erdos1020General.LowLineY22Denom
import Erdos1020General.LowLineY22Fits
import Erdos1020General.LowLineY22Head
import Erdos1020General.LowLineY22Product
import Erdos1020General.LowLineY22Span1

/-! The low region at the matching parameter 22, for every rank from three. Written by `notes/chord/smooth/line.py`. -/

namespace Erdos1020.LowLine.Y22
open RankThree Slice.SignWitness.Replay Symbolic Slice.Parameters Slice.Certificate Slice.Traces.Moments Dyad
open Erdos1020.Domains
set_option Elab.async false
set_option maxRecDepth 100000

theorem final : lastOk table charge sum602 err602 = true := by decide +kernel

theorem good : table.Good 88 := ⟨head,productPart1,gates,denomPart1,
  coefPart1⟩
theorem weights : charge.Good table := ⟨sizes,bias,fits,blockPart1,blocks_walk⟩
theorem total : Total table charge 602 sum602 err602 :=
  ((((((((Total.start table charge).next span1 rfl).next span24 rfl).next span48 rfl).next span72 rfl).next span126 rfl).next span206 rfl).next span298 rfl).next span405 rfl

/-- One certificate for the matching parameter 22 and all ranks. The statement is the body of `Stamp.Strict`. -/
theorem certificate {r : ℕ} (hr : 3 ≤ r) :
    ∃ w : Fin (height (22+1) .low) → ℝ,
    Factored (readAt w) 6 (shapes (22+1) .low) ∧
    ∀ y : ℕ → ℝ, y 0 = 1 → 1/(denominator (Wire.area 22 r) .low : ℝ) ≤ y 4 →
    (∀ j < width .low, |y j| ≤ (Score.get (costs (Wire.area 22 r) .low) j : ℝ)) →
    weighted y (gathered (target (exactInputs 22 r)) (reversed Gate.bank)
      Stamp.Archive.Low.layout (readAt w)) < 0 := by
  have R : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hs : (0:ℝ) ≤ ((r:ℝ)-3)/3 := by linarith
  have q := rank_inputs (Z := frame) (Table.head_ok head).ok hs hr (by ring) inputs
  exact LowLine.certificate (by norm_num) (by norm_num) hs good weights total final q.1 q.2

#print axioms certificate

end Erdos1020.LowLine.Y22
