import Erdos1020General.LowLineShape

/-! Numerators of the shared table, compared with the frozen layout.
Written by `notes/chord/smooth/forms.py`. -/

namespace Erdos1020.LowLine
open Symbolic Stamp.Archive Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem forms1021 : every formOk 1021 4 = true := by decide +kernel
theorem forms1025 : every formOk 1025 5 = true := by decide +kernel
theorem forms1030 : every formOk 1030 9 = true := by decide +kernel
theorem forms1039 : every formOk 1039 5 = true := by decide +kernel
theorem forms1044 : every formOk 1044 8 = true := by decide +kernel
theorem forms1052 : every formOk 1052 53 = true := by decide +kernel

theorem formsPart4 : every formOk 1021 84 = true :=
  (together (together forms1021 (together forms1025 forms1030 rfl rfl) rfl rfl) (together forms1039 (together forms1044 forms1052 rfl rfl) rfl rfl) rfl rfl)

end Erdos1020.LowLine
