import Erdos1020General.RankThreeFractions1

/-! Exact coefficients of the low region for every matching parameter at least four. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Certificate
set_option Elab.async false
set_option maxRecDepth 100000

theorem Low.coef296 : every Low.coefTest 296 28 = true := by decide +kernel

theorem Low.coef324 : every Low.coefTest 324 34 = true := by decide +kernel

theorem Low.coef358 : every Low.coefTest 358 26 = true := by decide +kernel

theorem Low.coefPart3 : every Low.coefTest 296 88 = true :=
  (every_join (every_join Low.coef296 Low.coef324 rfl) Low.coef358 rfl)

#print axioms Low.coefPart3

end Erdos1020.RankThree
