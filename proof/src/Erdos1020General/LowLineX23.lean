import Erdos1020General.LowLineX23Block
import Erdos1020General.LowLineX23Coef
import Erdos1020General.LowLineX23Denom
import Erdos1020General.LowLineX23Fits
import Erdos1020General.LowLineX23Head
import Erdos1020General.LowLineX23Product
import Erdos1020General.LowLineX23Span1

/-! The low region at the rank 23, for every matching parameter from 24 to 98. Written by `notes/chord/smooth/line.py`. -/

namespace Erdos1020.LowLine.X23
open RankThree Slice.SignWitness.Replay Symbolic Slice.Parameters Slice.Certificate Slice.Traces.Moments Dyad
open Erdos1020.Domains
set_option Elab.async false
set_option maxRecDepth 100000

theorem final : lastOk table charge sum602 err602 = true := by decide +kernel

theorem good : table.Good 1 := ⟨head,productPart1,gates,denomPart1,
  coefPart1⟩
theorem weights : charge.Good table := ⟨sizes,bias,fits,blockPart1,blocks_walk⟩
theorem total : Total table charge 602 sum602 err602 :=
  ((((((((Total.start table charge).next span1 rfl).next span24 rfl).next span48 rfl).next span72 rfl).next span126 rfl).next span206 rfl).next span298 rfl).next span405 rfl

/-- One certificate for the rank 23 and all matching parameters from 24 to 98. The statement is the body of `Stamp.Strict`. -/
theorem certificate {m : ℕ} (lo : 24 ≤ m) (hi : m ≤ 98) :
    ∃ w : Fin (height (m+1) .low) → ℝ,
    Factored (readAt w) 6 (shapes (m+1) .low) ∧
    ∀ y : ℕ → ℝ, y 0 = 1 → 1/(denominator (Wire.area m 23) .low : ℝ) ≤ y 4 →
    (∀ j < width .low, |y j| ≤ (Score.get (costs (Wire.area m 23) .low) j : ℝ)) →
    weighted y (gathered (target (exactInputs m 23)) (reversed Gate.bank)
      Stamp.Archive.Low.layout (readAt w)) < 0 := by
  have a : (24:ℝ) ≤ m := by exact_mod_cast lo
  have b : (m:ℝ) ≤ 98 := by exact_mod_cast hi
  have p : (0:ℝ) < 8*(99-m) := by linarith
  have hs : (0:ℝ) ≤ 33*(m-24)/(8*(99-m)) := div_nonneg (by linarith) p.le
  have q := row_inputs (Z := frame) (d := 22) (Table.head_ok head).ok hs (by omega : 2 ≤ m)
    (by have := p.ne'; have : (99:ℝ)-m ≠ 0 := by linarith
        field_simp; ring) inputs
  exact LowLine.certificate (by omega) (by omega) hs good weights total final q.1 q.2

#print axioms certificate

end Erdos1020.LowLine.X23
