import Erdos1020General.RankThreeFractions1

/-! Exact coefficients of the low region for every matching parameter at least four. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Certificate
set_option Elab.async false
set_option maxRecDepth 100000

theorem Low.coef384 : every Low.coefTest 384 20 = true := by decide +kernel

theorem Low.coef404 : every Low.coefTest 404 27 = true := by decide +kernel

theorem Low.coef431 : every Low.coefTest 431 22 = true := by decide +kernel

theorem Low.coefPart4 : every Low.coefTest 384 69 = true :=
  (every_join (every_join Low.coef384 Low.coef404 rfl) Low.coef431 rfl)

#print axioms Low.coefPart4

end Erdos1020.RankThree
