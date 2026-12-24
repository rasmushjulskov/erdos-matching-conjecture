import Erdos1020General.LowLineShape

/-! Numerators of the shared table, compared with the frozen layout.
Written by `notes/chord/smooth/forms.py`. -/

namespace Erdos1020.LowLine
open Symbolic Stamp.Archive Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem forms0 : every formOk 0 65 = true := by decide +kernel
theorem forms65 : every formOk 65 12 = true := by decide +kernel
theorem forms77 : every formOk 77 7 = true := by decide +kernel
theorem forms84 : every formOk 84 14 = true := by decide +kernel
theorem forms98 : every formOk 98 38 = true := by decide +kernel
theorem forms136 : every formOk 136 103 = true := by decide +kernel

theorem formsPart1 : every formOk 0 239 = true :=
  (together (together forms0 (together forms65 forms77 rfl rfl) rfl rfl) (together forms84 (together forms98 forms136 rfl rfl) rfl rfl) rfl rfl)

end Erdos1020.LowLine
