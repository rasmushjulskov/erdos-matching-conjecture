import Erdos1020General.CodeScanProof
import Erdos1020General.CodeLists

/-! Check the full monomial support of the basic rows. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

open Scan
set_option maxHeartbeats 15000000
set_option maxRecDepth 10000

theorem eqRows_scanned : Scanned standard basicMask eqRows := by scan_rows

theorem baseRows_scanned : Scanned standard basicMask baseRows := by scan_rows

theorem basePiece0_scanned : Scanned standard basicMask basePiece0 := by scan_rows

theorem basePiece8_scanned : Scanned standard basicMask basePiece8 := by scan_rows

theorem basePiece9_scanned : Scanned standard basicMask basePiece9 := by scan_rows

theorem basePiece10_scanned : Scanned standard basicMask basePiece10 := by scan_rows

theorem basePiece11_scanned : Scanned standard basicMask basePiece11 := by scan_rows

theorem basePiece12_scanned : Scanned standard basicMask basePiece12 := by scan_rows

theorem basePiece13_scanned : Scanned standard basicMask basePiece13 := by scan_rows

theorem basePiece14_scanned : Scanned standard basicMask basePiece14 := by scan_rows

theorem basePiece15_scanned : Scanned standard basicMask basePiece15 := by scan_rows

theorem basePiece16_scanned : Scanned standard basicMask basePiece16 := by scan_rows

theorem basePiece17_scanned : Scanned standard basicMask basePiece17 := by scan_rows

theorem basePiece23_scanned : Scanned standard basicMask basePiece23 := by scan_rows

theorem baseData_scanned : Scanned standard basicMask baseData :=
  (((((((((((basePiece0_scanned.append basePiece8_scanned).append basePiece9_scanned).append basePiece10_scanned).append basePiece11_scanned).append basePiece12_scanned).append basePiece13_scanned).append basePiece14_scanned).append basePiece15_scanned).append basePiece16_scanned).append basePiece17_scanned).append basePiece23_scanned)

#print axioms eqRows_scanned
#print axioms baseRows_scanned
#print axioms baseData_scanned
end Erdos1020.Slice.Traces.Moments.Code
