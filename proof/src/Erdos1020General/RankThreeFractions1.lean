import Erdos1020General.StampSaved
import Erdos1020General.RankThreeWeights
import Erdos1020General.RankThreeVerdict

/-! Exact coefficients of the low region for every matching parameter at least four. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Certificate
set_option Elab.async false
set_option maxRecDepth 100000

/-- The stored fraction of a coefficient, as it occurs in the frozen layout. -/
def Low.fetch : ℕ → Frac :=
  Stamp.Archive.unpack 1490 (fun i => Stamp.Archive.monomial (Stamp.Archive.Low.numerPow i)) Stamp.Archive.Low.numerRows
    Stamp.Archive.Low.divs

def Low.coefTest : ℕ → Bool :=
  coefOk Low.gateTop Low.gateBottom Low.fetch Low.common Low.coefs

theorem Low.coef0 : every Low.coefTest 0 51 = true := by decide +kernel

theorem Low.coef51 : every Low.coefTest 51 108 = true := by decide +kernel

theorem Low.coef159 : every Low.coefTest 159 43 = true := by decide +kernel

theorem Low.coefPart1 : every Low.coefTest 0 202 = true :=
  (every_join (every_join Low.coef0 Low.coef51 rfl) Low.coef159 rfl)

#print axioms Low.coefPart1

end Erdos1020.RankThree
