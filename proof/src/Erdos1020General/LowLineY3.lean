import Erdos1020General.LowLineY3Block
import Erdos1020General.LowLineY3Coef
import Erdos1020General.LowLineY3Denom
import Erdos1020General.LowLineY3Fits
import Erdos1020General.LowLineY3Head
import Erdos1020General.LowLineY3Product
import Erdos1020General.LowLineY3Span1

/-! The low region at the matching parameter 3, for every rank from three. Written by `notes/chord/smooth/line.py`. -/

namespace Erdos1020.LowLine.Y3
open RankThree Slice.SignWitness.Replay Symbolic Slice.Parameters Slice.Certificate Slice.Traces.Moments Dyad
open Erdos1020.Domains
set_option Elab.async false
set_option maxRecDepth 100000

theorem final : Four.lastOk table charge sum602 err602 = true := by decide +kernel

theorem good : table.Good 6 := ⟨head,productPart1,gates,denomPart1,
  coefPart1⟩
theorem weights : Four.Good charge table := ⟨sizes,room,bias,fits,blockPart1,blocks_walk⟩
theorem total : Four.Total table charge 602 sum602 err602 :=
  ((((((((Four.Total.start table charge).next span1 rfl).next span23 rfl).next span48 rfl).next span85 rfl).next span151 rfl).next span232 rfl).next span311 rfl).next span401 rfl

/-- One certificate for the matching parameter 3 and all ranks. The statement is the body of `Stamp.Strict`. -/
theorem certificate {r : ℕ} (hr : 3 ≤ r) :
    ∃ w : Fin (height (3+1) .low) → ℝ,
    Factored (readAt w) 6 (shapes (3+1) .low) ∧
    ∀ y : ℕ → ℝ, y 0 = 1 → 1/(denominator (Wire.area 3 r) .low : ℝ) ≤ y 4 →
    (∀ j < width .low, |y j| ≤ (Score.get (costs (Wire.area 3 r) .low) j : ℝ)) →
    weighted y (gathered (target (exactInputs 3 r)) (reversed Gate.bank)
      Stamp.Archive.FromFourLow.layout (readAt w)) < 0 := by
  have R : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hs : (0:ℝ) ≤ ((r:ℝ)-3)/3 := by linarith
  have q := rank_inputs (Z := frame) (Table.head_ok head).ok hs hr (by ring) inputs
  exact Four.certificate hs good weights total final q.1 q.2

#print axioms certificate

end Erdos1020.LowLine.Y3
