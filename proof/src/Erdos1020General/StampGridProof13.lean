import Erdos1020General.StampGridBase
import Erdos1020General.StampSplit

/-! Generated literals for the low region and the grid area. -/
namespace Erdos1020.Stamp.GridLow
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

def l2033_0 := line [34527543314,34561081385,34326544421,16173248767,17549086965,34594644001,17549054117]

theorem part2033_0 : piece 4 .low pal ((pick bulk .grid .low 2033).getD []) 0 7 l2033_0 = true := by decide +kernel

def l2033_7 := line [34293227533,16139788425,17582571640]

theorem part2033_7 : piece 4 .low pal ((pick bulk .grid .low 2033).getD []) 7 3 l2033_7 = true := by decide +kernel

def l2033_10 := line [34359738380,34159116314]

theorem part2033_10 : piece 4 .low pal ((pick bulk .grid .low 2033).getD []) 10 2 l2033_10 = true := by decide +kernel

def l2033_12 := line [34192584729,34393301019,34628198434]

theorem part2033_12 : piece 4 .low pal ((pick bulk .grid .low 2033).getD []) 12 3 l2033_12 = true := by decide +kernel

def l2033_15 := line [34661765158,34695327859,34728898678,17616126071,34460414079,34762440837,15468671111,16877994150,16206852352]

theorem part2033_15 : piece 4 .low pal ((pick bulk .grid .low 2033).getD []) 15 9 l2033_15 = true := by decide +kernel

def u2033 : Pocket.Fast.Batch := [((l2033_0 ++ l2033_7) ++ (l2033_10 ++ (l2033_12 ++ l2033_15)))]

theorem r2033 : check bulk .grid .low pal 2033 u2033 = true :=
  from_pieces (piece_join (piece_join part2033_0 part2033_7 rfl) (piece_join part2033_10 (piece_join part2033_12 part2033_15 rfl) rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem a2033 : Pocket.Fast.fits s 2033 u2033 = true := by decide +kernel

theorem b2033 : Span .grid .low pal s 2033 1 24 :=
  Span.piece r2033 a2033 (by decide +kernel) (by decide +kernel)

-- 1 rows, 5 cells, 5 distinct entries and 870 terms before sharing.
def u2034 : Pocket.Fast.Batch := [line [34796032004,16173531154,34829586435,34863108101,34896695310]]

theorem r2034 : check bulk .grid .low pal 2034 u2034 = true := by decide +kernel

theorem a2034 : Pocket.Fast.fits s 2034 u2034 = true := by decide +kernel

theorem b2034 : Span .grid .low pal s 2034 1 5 :=
  Span.piece r2034 a2034 (by decide +kernel) (by decide +kernel)

theorem group13 : Span .grid .low pal s 2033 2 29 :=
  (Span.join b2033 b2034 rfl)

#print axioms group13
end Erdos1020.Stamp.GridLow
