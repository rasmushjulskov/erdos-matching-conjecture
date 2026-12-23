import Erdos1020General.StampFourMediumBase

/-! Generated row data for four-medium. -/
namespace Erdos1020.Stamp.FourMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 3 entries and 4 terms before sharing.

def u50 : Pocket.Fast.Batch := [line [4362412032,4396081214,4429279295]]

theorem a50 : Numbered s 50 1 3 u50 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r50 : check markedFrame .four .medium pal 50 u50 = true :=
  by decide +kernel

theorem b50 : Interval .four .medium pal s 50 1 3 u50 :=
  Interval.direct r50 a50

def block0200 : Pocket.Fast.Batch :=
  u50

theorem proof0200 : Interval .four .medium pal s 50 1 3 block0200 := by
  unfold block0200
  with_reducible_and_instances exact b50

#print axioms proof0200
end Erdos1020.Stamp.FourMedium
