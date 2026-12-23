import Erdos1020General.StampGridLargeBase

/-! Generated row data for grid-large. -/
namespace Erdos1020.Stamp.GridLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 1 entries and 1 terms before sharing.

def u2486 : Pocket.Fast.Batch := [line [52849676288]]

theorem a2486 : Numbered s 2486 1 1 u2486 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r2486 : check markedFrame .grid .large pal 2486 u2486 = true :=
  by decide +kernel

theorem b2486 : Interval .grid .large pal s 2486 1 1 u2486 :=
  Interval.direct r2486 a2486

def block0400 : Pocket.Fast.Batch :=
  u2486

theorem proof0400 : Interval .grid .large pal s 2486 1 1 block0400 := by
  unfold block0400
  with_reducible_and_instances exact b2486

#print axioms proof0400
end Erdos1020.Stamp.GridLarge
