import Erdos1020General.StampGridMiddleBase

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 14 entries and 3576 terms before sharing.

def l2032_0 := line [34427011076,34460700690,16274128937,17683513381]

theorem piece2032_0 : piece 4 .middle pal ((pick bulk .grid .middle 2032).getD []) 0 4 l2032_0 = true := by decide +kernel

def l2032_4 := line [34494095363,17683537953,34292928525]

theorem piece2032_4 : piece 4 .middle pal ((pick bulk .grid .middle 2032).getD []) 4 3 l2032_4 = true := by decide +kernel

def l2032_7 := line [34326810636,34527690766,34561163283]

theorem piece2032_7 : piece 4 .middle pal ((pick bulk .grid .middle 2032).getD []) 7 3 l2032_7 = true := by decide +kernel

def l2032_10 := line [34594938907,34628206626,17012367475,15602917509]

theorem piece2032_10 : piece 4 .middle pal ((pick bulk .grid .middle 2032).getD []) 10 4 l2032_10 = true := by decide +kernel

def u2032 : Pocket.Fast.Batch := [((l2032_0 ++ l2032_4) ++ (l2032_7 ++ l2032_10))]

theorem a2032 : Numbered s 2032 1 14 u2032 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2032 : check bulk .grid .middle pal 2032 u2032 = true :=
  from_pieces (piece_join (piece_join piece2032_0 piece2032_4 rfl) (piece_join piece2032_7 piece2032_10 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b2032 : Interval .grid .middle pal s 2032 1 14 u2032 :=
  Interval.direct r2032 a2032

def block0202 : Pocket.Fast.Batch :=
  u2032

theorem proof0202 : Interval .grid .middle pal s 2032 1 14 block0202 := by
  unfold block0202
  with_reducible_and_instances exact b2032

#print axioms proof0202
end Erdos1020.Stamp.GridMiddle
