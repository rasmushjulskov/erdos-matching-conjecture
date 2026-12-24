import Erdos1020General.StampGridFarBase

/-! Generated row data for grid-far. -/
namespace Erdos1020.Stamp.GridFar
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 5 entries and 660 terms before sharing.

def u2028 : Pocket.Fast.Batch := [line [33554505732,17582632978,33588342787,33621659653,33655369742]]

theorem a2028 : Numbered s 2028 1 5 u2028 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2028 : check bulk .grid .far pal 2028 u2028 = true :=
  by decide +kernel

theorem b2028 : Interval .grid .far pal s 2028 1 5 u2028 :=
  Interval.direct r2028 a2028

-- 1 rows, 14 entries and 2274 terms before sharing.

def l2029_0 := line [33688834052,33722499090,16173367337,17582567461]

theorem piece2029_0 : piece 4 .far pal ((pick bulk .grid .far 2029).getD []) 0 4 l2029_0 = true := by decide +kernel

def l2029_4 := line [33756033027,17582592033,33554501645,33588322316,33789603854]

theorem piece2029_4 : piece 4 .far pal ((pick bulk .grid .far 2029).getD []) 4 5 l2029_4 = true := by decide +kernel

def l2029_9 := line [33822896147,33856655387,33890066466,16911462515,15502286981]

theorem piece2029_9 : piece 4 .far pal ((pick bulk .grid .far 2029).getD []) 9 5 l2029_9 = true := by decide +kernel

def u2029 : Pocket.Fast.Batch := [(l2029_0 ++ (l2029_4 ++ l2029_9))]

theorem a2029 : Numbered s 2029 1 14 u2029 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2029 : check bulk .grid .far pal 2029 u2029 = true :=
  from_pieces (piece_join piece2029_0 (piece_join piece2029_4 piece2029_9 rfl) rfl) (by decide +kernel) (by decide +kernel)

theorem b2029 : Interval .grid .far pal s 2029 1 14 u2029 :=
  Interval.direct r2029 a2029

def block0200 : Pocket.Fast.Batch :=
  (u2028 ++ u2029)

theorem proof0200 : Interval .grid .far pal s 2028 2 19 block0200 := by
  unfold block0200
  with_reducible_and_instances exact (Interval.join b2028 b2029 rfl)

#print axioms proof0200
end Erdos1020.Stamp.GridFar
