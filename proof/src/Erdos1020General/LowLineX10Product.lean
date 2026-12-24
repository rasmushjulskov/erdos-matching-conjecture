import Erdos1020General.LowLineX10Table

/-! The powers are products up to a small remainder. Written by `notes/chord/smooth/line.py`. -/

namespace Erdos1020.LowLine.X10
open RankThree Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem product0 : every table.powerOk 0 373 = true := by decide +kernel
theorem product373 : every table.powerOk 373 372 = true := by decide +kernel
theorem product745 : every table.powerOk 745 373 = true := by decide +kernel
theorem product1118 : every table.powerOk 1118 372 = true := by decide +kernel

theorem productPart1 : every table.powerOk 0 1490 = true :=
  (together (together product0 product373 rfl rfl) (together product745 product1118 rfl rfl) rfl rfl)

end Erdos1020.LowLine.X10
