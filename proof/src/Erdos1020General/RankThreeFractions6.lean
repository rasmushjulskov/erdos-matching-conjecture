import Erdos1020General.RankThreeFractions1

/-! Exact coefficients of the low region for every matching parameter at least four. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Certificate
set_option Elab.async false
set_option maxRecDepth 100000

theorem Low.coef579 : every Low.coefTest 579 29 = true := by decide +kernel

theorem Low.coef608 : every Low.coefTest 608 13 = true := by decide +kernel

theorem Low.coef621 : every Low.coefTest 621 18 = true := by decide +kernel

theorem Low.coefPart6 : every Low.coefTest 579 60 = true :=
  (every_join (every_join Low.coef579 Low.coef608 rfl) Low.coef621 rfl)

#print axioms Low.coefPart6

end Erdos1020.RankThree
