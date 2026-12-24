import Erdos1020General.StampGridMiddleBase

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 24 entries and 4685 terms before sharing.

def l2036_0 := line [35299377170,35333111849,35098099749,17213538559,16307466485,35366588449,16307536037]

theorem piece2036_0 : piece 4 .middle pal ((pick bulk .grid .middle 2036).getD []) 0 7 l2036_0 = true := by decide +kernel

def l2036_7 := line [35064745997,17716752521,15804313720]

theorem piece2036_7 : piece 4 .middle pal ((pick bulk .grid .middle 2036).getD []) 7 3 l2036_7 = true := by decide +kernel

def l2036_10 := line [35132010508,34930548762,34963951641]

theorem piece2036_10 : piece 4 .middle pal ((pick bulk .grid .middle 2036).getD []) 10 3 l2036_10 = true := by decide +kernel

def l2036_13 := line [35165093915,35400253474,35433496614]

theorem piece2036_13 : piece 4 .middle pal ((pick bulk .grid .middle 2036).getD []) 13 3 l2036_13 = true := by decide +kernel

def l2036_16 := line [35467210867,35500671094,15837712503,35232235647,35534352517,17750347911,16341184678,17247023360]

theorem piece2036_16 : piece 4 .middle pal ((pick bulk .grid .middle 2036).getD []) 16 8 l2036_16 = true := by decide +kernel

def u2036 : Pocket.Fast.Batch := [((l2036_0 ++ l2036_7) ++ (l2036_10 ++ (l2036_13 ++ l2036_16)))]

theorem a2036 : Numbered s 2036 1 24 u2036 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2036 : check bulk .grid .middle pal 2036 u2036 = true :=
  from_pieces (piece_join (piece_join piece2036_0 piece2036_7 rfl) (piece_join piece2036_10 (piece_join piece2036_13 piece2036_16 rfl) rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b2036 : Interval .grid .middle pal s 2036 1 24 u2036 :=
  Interval.direct r2036 a2036

def block0205 : Pocket.Fast.Batch :=
  u2036

theorem proof0205 : Interval .grid .middle pal s 2036 1 24 block0205 := by
  unfold block0205
  with_reducible_and_instances exact b2036

#print axioms proof0205
end Erdos1020.Stamp.GridMiddle
