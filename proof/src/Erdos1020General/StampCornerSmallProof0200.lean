import Erdos1020General.StampCornerSmallBase

/-! Generated row data for corner-small. -/
namespace Erdos1020.Stamp.CornerSmall
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 3 entries and 4 terms before sharing.

def u50 : Pocket.Fast.Batch := [line [4362440704,4396081214,4429287487]]

theorem a50 : Numbered s 50 1 3 u50 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r50 : check markedFrame .corner .small pal 50 u50 = true :=
  by decide +kernel

theorem b50 : Interval .corner .small pal s 50 1 3 u50 :=
  Interval.direct r50 a50

def block0200 : Pocket.Fast.Batch :=
  u50

theorem proof0200 : Interval .corner .small pal s 50 1 3 block0200 := by
  unfold block0200
  with_reducible_and_instances exact b50

#print axioms proof0200
end Erdos1020.Stamp.CornerSmall
