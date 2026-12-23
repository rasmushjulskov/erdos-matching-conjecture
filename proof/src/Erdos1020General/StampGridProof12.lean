import Erdos1020General.StampGridBase
import Erdos1020General.StampSplit

/-! Generated literals for the low region and the grid area. -/
namespace Erdos1020.Stamp.GridLow
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

-- 1 rows, 5 cells, 5 distinct entries and 1023 terms before sharing.
def u2031 : Pocket.Fast.Batch := [line [34158936068,17549017106,34192572419,34225733637,34259357710]]

theorem r2031 : check bulk .grid .low pal 2031 u2031 = true := by decide +kernel

theorem a2031 : Pocket.Fast.fits s 2031 u2031 = true := by decide +kernel

theorem b2031 : Span .grid .low pal s 2031 1 5 :=
  Span.piece r2031 a2031 (by decide +kernel) (by decide +kernel)

def l2032_0 := line [34293166084,34326581266,16139939881,17548992549]

theorem part2032_0 : piece 4 .low pal ((pick bulk .grid .low 2032).getD []) 0 4 l2032_0 = true := by decide +kernel

def l2032_4 := line [34359738371,17549004833,34158993421]

theorem part2032_4 : piece 4 .low pal ((pick bulk .grid .low 2032).getD []) 4 3 l2032_4 = true := by decide +kernel

def l2032_7 := line [34192580620,34393309198,34426884115]

theorem part2032_7 : piece 4 .low pal ((pick bulk .grid .low 2032).getD []) 7 3 l2032_7 = true := by decide +kernel

def l2032_10 := line [34460422171,34493976610,16878141555,15468650629]

theorem part2032_10 : piece 4 .low pal ((pick bulk .grid .low 2032).getD []) 10 4 l2032_10 = true := by decide +kernel

def u2032 : Pocket.Fast.Batch := [((l2032_0 ++ l2032_4) ++ (l2032_7 ++ l2032_10))]

theorem r2032 : check bulk .grid .low pal 2032 u2032 = true :=
  from_pieces (piece_join (piece_join part2032_0 part2032_4 rfl) (piece_join part2032_7 part2032_10 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem a2032 : Pocket.Fast.fits s 2032 u2032 = true := by decide +kernel

theorem b2032 : Span .grid .low pal s 2032 1 14 :=
  Span.piece r2032 a2032 (by decide +kernel) (by decide +kernel)

theorem group12 : Span .grid .low pal s 2031 2 19 :=
  (Span.join b2031 b2032 rfl)

#print axioms group12
end Erdos1020.Stamp.GridLow
