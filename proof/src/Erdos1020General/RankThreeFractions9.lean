import Erdos1020General.RankThreeFractions1

/-! Exact coefficients of the low region for every matching parameter at least four. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Certificate
set_option Elab.async false
set_option maxRecDepth 100000

theorem Low.coef960 : every Low.coefTest 960 124 = true := by decide +kernel

theorem Low.coef1084 : every Low.coefTest 1084 21 = true := by decide +kernel

theorem Low.coefPart9 : every Low.coefTest 960 145 = true :=
  (every_join Low.coef960 Low.coef1084 rfl)

#print axioms Low.coefPart9

end Erdos1020.RankThree
