import Erdos1020General.StampGridMiddleBase

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 14 entries and 3212 terms before sharing.

def l2035_0 := line [35064737796,35098112018,17716760617,16307613733]

theorem piece2035_0 : piece 4 .middle pal ((pick bulk .grid .middle 2035).getD []) 0 4 l2035_0 = true := by decide +kernel

def l2035_4 := line [35132014595,16307621921,34930479117]

theorem piece2035_4 : piece 4 .middle pal ((pick bulk .grid .middle 2035).getD []) 4 3 l2035_4 = true := by decide +kernel

def l2035_7 := line [34963951628,35165077518,35198750739,35232280603,35266002978,16341295219,17750397061]

theorem piece2035_7 : piece 4 .middle pal ((pick bulk .grid .middle 2035).getD []) 7 7 l2035_7 = true := by decide +kernel

def u2035 : Pocket.Fast.Batch := [(l2035_0 ++ (l2035_4 ++ l2035_7))]

theorem a2035 : Numbered s 2035 1 14 u2035 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2035 : check bulk .grid .middle pal 2035 u2035 = true :=
  from_pieces (piece_join piece2035_0 (piece_join piece2035_4 piece2035_7 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b2035 : Interval .grid .middle pal s 2035 1 14 u2035 :=
  Interval.direct r2035 a2035

def block0204 : Pocket.Fast.Batch :=
  u2035

theorem proof0204 : Interval .grid .middle pal s 2035 1 14 block0204 := by
  unfold block0204
  with_reducible_and_instances exact b2035

#print axioms proof0204
end Erdos1020.Stamp.GridMiddle
