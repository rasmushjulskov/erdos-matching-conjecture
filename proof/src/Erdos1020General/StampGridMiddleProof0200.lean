import Erdos1020General.StampGridMiddleBase

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 5 entries and 659 terms before sharing.

def u2028 : Pocket.Fast.Batch := [line [33655517188,17683562514,33688825859,33722339333,33755885582]]

theorem a2028 : Numbered s 2028 1 5 u2028 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2028 : check bulk .grid .middle pal 2028 u2028 = true :=
  by decide +kernel

theorem b2028 : Interval .grid .middle pal s 2028 1 5 u2028 :=
  Interval.direct r2028 a2028

-- 1 rows, 14 entries and 2271 terms before sharing.

def l2029_0 := line [33789845508,33822900242,16274133033,17683517477]

theorem piece2029_0 : piece 4 .middle pal ((pick bulk .grid .middle 2029).getD []) 0 4 l2029_0 = true := by decide +kernel

def l2029_4 := line [33856770051,17683542049,33655513101,33688854540,33890082830]

theorem piece2029_4 : piece 4 .middle pal ((pick bulk .grid .middle 2029).getD []) 4 5 l2029_4 = true := by decide +kernel

def l2029_9 := line [33923735571,33957171227,33990905890,17012371571,15602921605]

theorem piece2029_9 : piece 4 .middle pal ((pick bulk .grid .middle 2029).getD []) 9 5 l2029_9 = true := by decide +kernel

def u2029 : Pocket.Fast.Batch := [(l2029_0 ++ (l2029_4 ++ l2029_9))]

theorem a2029 : Numbered s 2029 1 14 u2029 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2029 : check bulk .grid .middle pal 2029 u2029 = true :=
  from_pieces (piece_join piece2029_0 (piece_join piece2029_4 piece2029_9 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b2029 : Interval .grid .middle pal s 2029 1 14 u2029 :=
  Interval.direct r2029 a2029

def block0200 : Pocket.Fast.Batch :=
  (u2028 ++ u2029)

theorem proof0200 : Interval .grid .middle pal s 2028 2 19 block0200 := by
  unfold block0200
  with_reducible_and_instances exact (Interval.join b2028 b2029 rfl)

#print axioms proof0200
end Erdos1020.Stamp.GridMiddle
