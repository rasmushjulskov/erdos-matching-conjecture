import Erdos1020General.StampGridMiddleBase

/-! Generated row data for grid-middle. -/
namespace Erdos1020.Stamp.GridMiddle
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 3 rows, 6 entries and 6 terms before sharing.

def u143 : Pocket.Fast.Batch := [line [3859349504,4201],line [3926380544,3791659114],line [3926376448,4202]]

theorem a143 : Numbered s 143 3 6 u143 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r143 : check bulk .grid .middle pal 143 u143 = true :=
  by decide +kernel

theorem b143 : Interval .grid .middle pal s 143 3 6 u143 :=
  Interval.direct r143 a143

def block0003 : Pocket.Fast.Batch :=
  u143

theorem proof0003 : Interval .grid .middle pal s 143 3 6 block0003 := by
  unfold block0003
  with_reducible_and_instances exact b143

#print axioms proof0003
end Erdos1020.Stamp.GridMiddle
