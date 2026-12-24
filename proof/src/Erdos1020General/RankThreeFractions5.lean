import Erdos1020General.RankThreeFractions1

/-! Exact coefficients of the low region for every matching parameter at least four. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Certificate
set_option Elab.async false
set_option maxRecDepth 100000

theorem Low.coef453 : every Low.coefTest 453 45 = true := by decide +kernel

theorem Low.coef498 : every Low.coefTest 498 50 = true := by decide +kernel

theorem Low.coef548 : every Low.coefTest 548 31 = true := by decide +kernel

theorem Low.coefPart5 : every Low.coefTest 453 126 = true :=
  (every_join (every_join Low.coef453 Low.coef498 rfl) Low.coef548 rfl)

#print axioms Low.coefPart5

end Erdos1020.RankThree
