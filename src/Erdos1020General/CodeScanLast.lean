import Erdos1020General.CodeScanFirst

/-! Check the full monomial support of the additional marked rows. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

open Scan
set_option maxHeartbeats 15000000
set_option maxRecDepth 10000

theorem traceRows_scanned : Scanned standard markedMask traceRows := by scan_rows

theorem tracePiece0_scanned : Scanned standard markedMask tracePiece0 := by scan_rows

theorem tracePiece23_scanned : Scanned standard markedMask tracePiece23 := by scan_rows

theorem tracePiece25_scanned : Scanned standard markedMask tracePiece25 := by scan_rows

theorem tracePiece27_scanned : Scanned standard markedMask tracePiece27 := by scan_rows

theorem tracePiece29_scanned : Scanned standard markedMask tracePiece29 := by scan_rows

theorem tracePiece31_scanned : Scanned standard markedMask tracePiece31 := by scan_rows

theorem tracePiece33_scanned : Scanned standard markedMask tracePiece33 := by scan_rows

theorem tracePiece34_scanned : Scanned standard markedMask tracePiece34 := by scan_rows

theorem tracePiece35_scanned : Scanned standard markedMask tracePiece35 := by scan_rows

theorem tracePiece37_scanned : Scanned standard markedMask tracePiece37 := by scan_rows

theorem tracePiece39_scanned : Scanned standard markedMask tracePiece39 := by scan_rows

theorem tracePiece41_scanned : Scanned standard markedMask tracePiece41 := by scan_rows

theorem tracePiece42_scanned : Scanned standard markedMask tracePiece42 := by scan_rows

theorem tracePiece43_scanned : Scanned standard markedMask tracePiece43 := by scan_rows

theorem tracePiece44_scanned : Scanned standard markedMask tracePiece44 := by scan_rows

theorem tracePiece45_scanned : Scanned standard markedMask tracePiece45 := by scan_rows

theorem tracePiece50_scanned : Scanned standard markedMask tracePiece50 := by scan_rows

theorem tracePiece58_scanned : Scanned standard markedMask tracePiece58 := by scan_rows

theorem tracePiece66_scanned : Scanned standard markedMask tracePiece66 := by scan_rows

theorem traceData_scanned : Scanned standard markedMask traceData :=
  ((((((((((((((((((tracePiece0_scanned.append tracePiece23_scanned).append tracePiece25_scanned).append tracePiece27_scanned).append tracePiece29_scanned).append tracePiece31_scanned).append tracePiece33_scanned).append tracePiece34_scanned).append tracePiece35_scanned).append tracePiece37_scanned).append tracePiece39_scanned).append tracePiece41_scanned).append tracePiece42_scanned).append tracePiece43_scanned).append tracePiece44_scanned).append tracePiece45_scanned).append tracePiece50_scanned).append tracePiece58_scanned).append tracePiece66_scanned)

#print axioms traceRows_scanned
#print axioms traceData_scanned
end Erdos1020.Slice.Traces.Moments.Code
