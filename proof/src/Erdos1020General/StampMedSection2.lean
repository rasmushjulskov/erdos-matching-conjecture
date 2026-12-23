import Erdos1020General.StampMedProof200
import Erdos1020General.StampMedProof201
import Erdos1020General.StampMedProof202

/-! Generated row data for the medium region in the two-parameter corner. -/
namespace Erdos1020.Stamp.CornerMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def section2 : Pocket.Fast.Batch :=
  (block200 ++ (block201 ++ block202))

theorem reuse2 : Port .grid .low prior GridLow.root 146 .corner .medium nextId s 364 2028 9241 section2 := by
  unfold section2
  with_reducible_and_instances exact (Port.join proof200 (Port.join proof201 proof202 rfl rfl) rfl rfl)

theorem part2 : Interval .corner .medium pal s 364 2028 9241 section2 :=
  Port.done reuse2 GridLow.origin (by decide +kernel)
    (Common.shared_part .corner (z := .medium) rfl) old fresh

#print axioms part2
end Erdos1020.Stamp.CornerMedium
