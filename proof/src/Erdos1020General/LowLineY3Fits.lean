import Erdos1020General.LowLineY3Weights

/-! Sizes of the weights and the order of the blocks. Written by `notes/chord/smooth/line.py`. -/

namespace Erdos1020.LowLine.Y3
open RankThree Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem bias : charge.Q.fits charge.Q.bias = true := by decide +kernel
theorem fits : every charge.fitsOk 0 2062 = true := by decide +kernel
theorem blocks_walk : walk charge.Q (Four.weight charge) (Four.size charge) 6 (Slice.Traces.Moments.shapes 4 .low) = true := by
  decide +kernel

end Erdos1020.LowLine.Y3
