import Erdos1020General.StampGridMediumBase

/-! Generated row data for grid-medium. -/
namespace Erdos1020.Stamp.GridMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 1 entries and 1 terms before sharing.

def u2486 : Pocket.Fast.Batch := [line [53788835840]]

theorem a2486 : Numbered s 2486 1 1 u2486 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b2486 : Port .corner .medium prior CornerMedium.root 2486 .grid .medium nextId s 2486 1 1 u2486 :=
  ⟨Index.same (Index.words .corner .medium) (Index.words .grid .medium) (by decide +kernel),a2486⟩

def block0900 : Pocket.Fast.Batch :=
  u2486

theorem proof0900 : Port .corner .medium prior CornerMedium.root 2486 .grid .medium nextId s 2486 1 1 block0900 := by
  unfold block0900
  with_reducible_and_instances exact b2486

#print axioms proof0900
end Erdos1020.Stamp.GridMedium
