import Erdos1020General.StampCornerSmallBase

/-! Generated row data for corner-small. -/
namespace Erdos1020.Stamp.CornerSmall
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 1 rows, 1 entries and 1 terms before sharing.

def u2486 : Pocket.Fast.Batch := [line [53687197696]]

theorem a2486 : Numbered s 2486 1 1 u2486 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b2486 : Port .grid .small prior GridSmall.root 2486 .corner .small nextId s 2486 1 1 u2486 :=
  ⟨Index.same (Index.words .grid .small) (Index.words .corner .small) (by decide +kernel),a2486⟩

def block0900 : Pocket.Fast.Batch :=
  u2486

theorem proof0900 : Port .grid .small prior GridSmall.root 2486 .corner .small nextId s 2486 1 1 block0900 := by
  unfold block0900
  with_reducible_and_instances exact b2486

#print axioms proof0900
end Erdos1020.Stamp.CornerSmall
