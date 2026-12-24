import Erdos1020General.StampCornerLargeBase

/-! Generated row data for corner-large. -/
namespace Erdos1020.Stamp.CornerLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 1 entries and 1 terms before sharing.

def u2486 : Pocket.Fast.Batch := [line [52747837440]]

theorem a2486 : Numbered s 2486 1 1 u2486 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b2486 : Port .grid .large prior GridLarge.root 2486 .corner .large nextId s 2486 1 1 u2486 :=
  ⟨Index.same (Index.words .grid .large) (Index.words .corner .large) (by decide +kernel),a2486⟩

def block0900 : Pocket.Fast.Batch :=
  u2486

theorem proof0900 : Port .grid .large prior GridLarge.root 2486 .corner .large nextId s 2486 1 1 block0900 := by
  unfold block0900
  with_reducible_and_instances exact b2486

#print axioms proof0900
end Erdos1020.Stamp.CornerLarge
