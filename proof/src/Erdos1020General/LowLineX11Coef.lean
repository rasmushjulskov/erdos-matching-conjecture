import Erdos1020General.LowLineX11Table

/-! The coefficients of the low region. Written by `notes/chord/smooth/line.py`. -/

namespace Erdos1020.LowLine.X11
open RankThree Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

theorem coef0 : every table.coefOk 0 84 = true := by decide +kernel
theorem coef84 : every table.coefOk 84 155 = true := by decide +kernel
theorem coef239 : every table.coefOk 239 220 = true := by decide +kernel
theorem coef459 : every table.coefOk 459 234 = true := by decide +kernel
theorem coef693 : every table.coefOk 693 163 = true := by decide +kernel
theorem coef856 : every table.coefOk 856 165 = true := by decide +kernel
theorem coef1021 : every table.coefOk 1021 18 = true := by decide +kernel
theorem coef1039 : every table.coefOk 1039 66 = true := by decide +kernel

theorem coefPart1 : every table.coefOk 0 1105 = true :=
  (together (together (together coef0 coef84 rfl rfl) (together coef239 coef459 rfl rfl) rfl rfl) (together (together coef693 coef856 rfl rfl) (together coef1021 coef1039 rfl rfl) rfl rfl) rfl rfl)

end Erdos1020.LowLine.X11
