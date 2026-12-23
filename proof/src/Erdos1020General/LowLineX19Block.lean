import Erdos1020General.LowLineX19Weights

/-! The weights are Gram matrices. Written by `notes/chord/smooth/line.py`. -/

namespace Erdos1020.LowLine.X19
open RankThree Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem block0 : every charge.blockOk 0 325 = true := by decide +kernel
theorem block325 : every charge.blockOk 325 315 = true := by decide +kernel
theorem block640 : every charge.blockOk 640 315 = true := by decide +kernel
theorem block955 : every charge.blockOk 955 315 = true := by decide +kernel
theorem block1270 : every charge.blockOk 1270 315 = true := by decide +kernel
theorem block1585 : every charge.blockOk 1585 607 = true := by decide +kernel

theorem blockPart1 : every charge.blockOk 0 2192 = true :=
  (together (together block0 (together block325 block640 rfl rfl) rfl rfl) (together block955 (together block1270 block1585 rfl rfl) rfl rfl) rfl rfl)

end Erdos1020.LowLine.X19
