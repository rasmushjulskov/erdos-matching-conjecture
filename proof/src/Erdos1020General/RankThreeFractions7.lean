import Erdos1020General.RankThreeFractions1

/-! Exact coefficients of the low region for every matching parameter at least four. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Certificate
set_option Elab.async false
set_option maxRecDepth 100000

theorem Low.coef639 : every Low.coefTest 639 84 = true := by decide +kernel

theorem Low.coef723 : every Low.coefTest 723 25 = true := by decide +kernel

theorem Low.coef748 : every Low.coefTest 748 28 = true := by decide +kernel

theorem Low.coefPart7 : every Low.coefTest 639 137 = true :=
  (every_join (every_join Low.coef639 Low.coef723 rfl) Low.coef748 rfl)

#print axioms Low.coefPart7

end Erdos1020.RankThree
