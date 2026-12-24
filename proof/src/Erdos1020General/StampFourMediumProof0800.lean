import Erdos1020General.StampFourMediumBase

/-! Generated row data for four-medium. -/
namespace Erdos1020.Stamp.FourMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 1 entries and 1 terms before sharing.

def u2356 : Pocket.Fast.Batch := [line [53620527104]]

theorem a2356 : Numbered s 2356 1 1 u2356 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2356 : check markedFrame .four .medium pal 2356 u2356 = true :=
  by decide +kernel

theorem b2356 : Interval .four .medium pal s 2356 1 1 u2356 :=
  Interval.direct r2356 a2356

def block0800 : Pocket.Fast.Batch :=
  u2356

theorem proof0800 : Interval .four .medium pal s 2356 1 1 block0800 := by
  unfold block0800
  with_reducible_and_instances exact b2356

#print axioms proof0800
end Erdos1020.Stamp.FourMedium
