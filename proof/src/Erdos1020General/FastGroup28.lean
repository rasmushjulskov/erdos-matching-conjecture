import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1125 : Batch := [
  [(13,68,143087337796041967828500000), (12,87,-143087337796041967828500000)]]

theorem piece1125 : Accounts 4 3 .low data.D (copy data.a) 1125 1 2 := by
  apply Accounts.of_piece (l := part1125)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group28 : Accounts 4 3 .low data.D (copy data.a) 1125 1 2 :=
  piece1125

#print axioms group28
end Erdos1020.Pocket.Fast.K5
