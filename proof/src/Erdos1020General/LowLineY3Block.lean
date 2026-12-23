import Erdos1020General.LowLineY3Weights

/-! The weights are Gram matrices. Written by `notes/chord/smooth/line.py`. -/

namespace Erdos1020.LowLine.Y3
open RankThree Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem block0 : every (Four.blockOk charge) 0 195 = true := by decide +kernel
theorem block195 : every (Four.blockOk charge) 195 315 = true := by decide +kernel
theorem block510 : every (Four.blockOk charge) 510 315 = true := by decide +kernel
theorem block825 : every (Four.blockOk charge) 825 315 = true := by decide +kernel
theorem block1140 : every (Four.blockOk charge) 1140 315 = true := by decide +kernel
theorem block1455 : every (Four.blockOk charge) 1455 607 = true := by decide +kernel

theorem blockPart1 : every (Four.blockOk charge) 0 2062 = true :=
  (together (together block0 (together block195 block510 rfl rfl) rfl rfl) (together block825 (together block1140 block1455 rfl rfl) rfl rfl) rfl rfl)

end Erdos1020.LowLine.Y3
