import Erdos1020General.RankThreeFractions1

/-! Exact coefficients of the low region for every matching parameter at least four. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Certificate
set_option Elab.async false
set_option maxRecDepth 100000

theorem Low.coef202 : every Low.coefTest 202 39 = true := by decide +kernel

theorem Low.coef241 : every Low.coefTest 241 29 = true := by decide +kernel

theorem Low.coef270 : every Low.coefTest 270 26 = true := by decide +kernel

theorem Low.coefPart2 : every Low.coefTest 202 94 = true :=
  (every_join (every_join Low.coef202 Low.coef241 rfl) Low.coef270 rfl)

#print axioms Low.coefPart2

end Erdos1020.RankThree
