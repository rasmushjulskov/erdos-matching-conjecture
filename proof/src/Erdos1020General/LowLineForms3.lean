import Erdos1020General.LowLineShape

/-! Numerators of the shared table, compared with the frozen layout.
Written by `notes/chord/smooth/forms.py`. -/

namespace Erdos1020.LowLine
open Symbolic Stamp.Archive Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem forms693 : every formOk 693 74 = true := by decide +kernel
theorem forms767 : every formOk 767 39 = true := by decide +kernel
theorem forms806 : every formOk 806 50 = true := by decide +kernel
theorem forms856 : every formOk 856 78 = true := by decide +kernel
theorem forms934 : every formOk 934 72 = true := by decide +kernel
theorem forms1006 : every formOk 1006 15 = true := by decide +kernel

theorem formsPart3 : every formOk 693 328 = true :=
  (together (together forms693 (together forms767 forms806 rfl rfl) rfl rfl) (together forms856 (together forms934 forms1006 rfl rfl) rfl rfl) rfl rfl)

end Erdos1020.LowLine
