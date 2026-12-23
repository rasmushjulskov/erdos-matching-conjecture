import Erdos1020General.LowLineShape

/-! Numerators of the shared table, compared with the frozen layout.
Written by `notes/chord/smooth/forms.py`. -/

namespace Erdos1020.LowLine
open Symbolic Stamp.Archive Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem forms239 : every formOk 239 79 = true := by decide +kernel
theorem forms318 : every formOk 318 76 = true := by decide +kernel
theorem forms394 : every formOk 394 65 = true := by decide +kernel
theorem forms459 : every formOk 459 133 = true := by decide +kernel
theorem forms592 : every formOk 592 52 = true := by decide +kernel
theorem forms644 : every formOk 644 49 = true := by decide +kernel

theorem formsPart2 : every formOk 239 454 = true :=
  (together (together forms239 (together forms318 forms394 rfl rfl) rfl rfl) (together forms459 (together forms592 forms644 rfl rfl) rfl rfl) rfl rfl)

end Erdos1020.LowLine
