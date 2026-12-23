import Erdos1020General.RankThreeFractions1

/-! Exact coefficients of the low region for every matching parameter at least four. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Certificate
set_option Elab.async false
set_option maxRecDepth 100000

theorem Low.coef776 : every Low.coefTest 776 11 = true := by decide +kernel

theorem Low.coef787 : every Low.coefTest 787 17 = true := by decide +kernel

theorem Low.coef804 : every Low.coefTest 804 156 = true := by decide +kernel

theorem Low.coefPart8 : every Low.coefTest 776 184 = true :=
  (every_join (every_join Low.coef776 Low.coef787 rfl) Low.coef804 rfl)

#print axioms Low.coefPart8

end Erdos1020.RankThree
