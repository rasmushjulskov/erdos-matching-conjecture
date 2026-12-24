import Erdos1020General.StampMedProof000

/-! Generated row data for the medium region in the two-parameter corner. -/
namespace Erdos1020.Stamp.CornerMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def section0 : Pocket.Fast.Batch :=
  block000

theorem reuse0 : Port .grid .low prior GridLow.root 0 .corner .medium nextId s 0 16 189 section0 := by
  unfold section0
  with_reducible_and_instances exact proof000

theorem part0 : Interval .corner .medium pal s 0 16 189 section0 :=
  Port.done reuse0 GridLow.origin (by decide +kernel)
    (Common.initial_part .corner (z := .medium) rfl) old fresh

#print axioms part0
end Erdos1020.Stamp.CornerMedium
