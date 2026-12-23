import Erdos1020General.LowLineY18Weights

/-! Sizes of the weights and the order of the blocks. Written by `notes/chord/smooth/line.py`. -/

namespace Erdos1020.LowLine.Y18
open RankThree Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem bias : charge.Q.fits charge.Q.bias = true := by decide +kernel
theorem fits : every charge.fitsOk 0 2192 = true := by decide +kernel
theorem blocks_walk : walk charge.Q charge.weight charge.size 6 (Slice.Traces.Moments.shapes 5 .low) = true := by
  decide +kernel

end Erdos1020.LowLine.Y18
