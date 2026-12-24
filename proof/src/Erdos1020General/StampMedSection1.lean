import Erdos1020General.StampMedProof100
import Erdos1020General.StampMedProof101
import Erdos1020General.StampMedProof102

/-! Generated row data for the medium region in the two-parameter corner. -/
namespace Erdos1020.Stamp.CornerMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def section1 : Pocket.Fast.Batch :=
  (block100 ++ (block101 ++ block102))

theorem part1 : Interval .corner .medium pal s 16 348 1468 section1 :=
  (Interval.join proof100 (Interval.join proof101 proof102 rfl) rfl)

#print axioms part1
end Erdos1020.Stamp.CornerMedium
