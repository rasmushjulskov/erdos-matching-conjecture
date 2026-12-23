import Erdos1020General.StampGridBase
import Erdos1020General.StampSplit

/-! Generated literals for the low region and the grid area. -/
namespace Erdos1020.Stamp.GridLow
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

def l2035_0 := line [34930266116,34963804178,17582571561,16173490213]

theorem part2035_0 : piece 4 .low pal ((pick bulk .grid .low 2035).getD []) 0 4 l2035_0 = true := by decide +kernel

def l2035_4 := line [34997395459,16173494305,34796032013,34829578252]

theorem part2035_4 : piece 4 .low pal ((pick bulk .grid .low 2035).getD []) 4 4 l2035_4 = true := by decide +kernel

def l2035_8 := line [35030917134,35064463379,35098058779,35131531298,16206958707,17616130181]

theorem part2035_8 : piece 4 .low pal ((pick bulk .grid .low 2035).getD []) 8 6 l2035_8 = true := by decide +kernel

def u2035 : Pocket.Fast.Batch := [(l2035_0 ++ (l2035_4 ++ l2035_8))]

theorem r2035 : check bulk .grid .low pal 2035 u2035 = true :=
  from_pieces (piece_join part2035_0 (piece_join part2035_4 part2035_8 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem a2035 : Pocket.Fast.fits s 2035 u2035 = true := by decide +kernel

theorem b2035 : Span .grid .low pal s 2035 1 14 :=
  Span.piece r2035 a2035 (by decide +kernel) (by decide +kernel)

theorem group14 : Span .grid .low pal s 2035 1 14 :=
  b2035

#print axioms group14
end Erdos1020.Stamp.GridLow
