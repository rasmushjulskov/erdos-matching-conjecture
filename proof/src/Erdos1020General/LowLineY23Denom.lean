import Erdos1020General.LowLineY23Table

/-! The inverse denominators. Written by `notes/chord/smooth/line.py`. -/

namespace Erdos1020.LowLine.Y23
open RankThree Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem denom0 : every table.rowOk 0 257 = true := by decide +kernel
theorem denom257 : every table.rowOk 257 257 = true := by decide +kernel

theorem denomPart1 : every table.rowOk 0 514 = true :=
  (together denom0 denom257 rfl rfl)

end Erdos1020.LowLine.Y23
