import Erdos1020General.StampGridMiddleBase

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 24 entries and 5213 terms before sharing.

def l2033_0 := line [34661957650,34695389225,34460700709,16307523839,17683296501,34729136161,17683378341]

theorem piece2033_0 : piece 4 .middle pal ((pick bulk .grid .middle 2033).getD []) 0 7 l2033_0 = true := by decide +kernel

def l2033_7 := line [34427039757,16274002057,17716752504]

theorem piece2033_7 : piece 4 .middle pal ((pick bulk .grid .middle 2033).getD []) 7 3 l2033_7 = true := by decide +kernel

def l2033_10 := line [34494132236,34293006362]

theorem piece2033_10 : piece 4 .middle pal ((pick bulk .grid .middle 2033).getD []) 10 2 l2033_10 = true := by decide +kernel

def l2033_12 := line [34326814745,34527731739,34762473506]

theorem piece2033_12 : piece 4 .middle pal ((pick bulk .grid .middle 2033).getD []) 12 3 l2033_12 = true := by decide +kernel

def l2033_15 := line [34796093478,34829660275,34863308918,17750388855,34594967679,34896625797,15602884743,17012252838,16341111040]

theorem piece2033_15 : piece 4 .middle pal ((pick bulk .grid .middle 2033).getD []) 15 9 l2033_15 = true := by decide +kernel

def u2033 : Pocket.Fast.Batch := [((l2033_0 ++ l2033_7) ++ (l2033_10 ++ (l2033_12 ++ l2033_15)))]

theorem a2033 : Numbered s 2033 1 24 u2033 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2033 : check bulk .grid .middle pal 2033 u2033 = true :=
  from_pieces (piece_join (piece_join piece2033_0 piece2033_7 rfl) (piece_join piece2033_10 (piece_join piece2033_12 piece2033_15 rfl) rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b2033 : Interval .grid .middle pal s 2033 1 24 u2033 :=
  Interval.direct r2033 a2033

-- 1 rows, 5 entries and 950 terms before sharing.

def u2034 : Pocket.Fast.Batch := [line [34930454532,16307626002,34963910659,34997420037,35030896654]]

theorem a2034 : Numbered s 2034 1 5 u2034 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2034 : check bulk .grid .middle pal 2034 u2034 = true :=
  by decide +kernel

theorem b2034 : Interval .grid .middle pal s 2034 1 5 u2034 :=
  Interval.direct r2034 a2034

def block0203 : Pocket.Fast.Batch :=
  (u2033 ++ u2034)

theorem proof0203 : Interval .grid .middle pal s 2033 2 29 block0203 := by
  unfold block0203
  with_reducible_and_instances exact (Interval.join b2033 b2034 rfl)

#print axioms proof0203
end Erdos1020.Stamp.GridMiddle
