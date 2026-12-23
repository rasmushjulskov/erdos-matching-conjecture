import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1179 : Batch := [
  [(52,57,333195969090042508249800000), (26,83,241658614944426434554800000), (162,11,-362487922416639651832200000)]]

theorem piece1179 : Accounts 4 3 .low data.D (copy data.a) 1179 1 3 := by
  apply Accounts.of_piece (l := part1179)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1180 : Batch := [
  [(53,67,1181331163137423438340200000), (54,57,32953447492421786530200000), (461,7,-362487922416639651832200000)]]

theorem piece1180 : Accounts 4 3 .low data.D (copy data.a) 1180 1 3 := by
  apply Accounts.of_piece (l := part1180)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group37 : Accounts 4 3 .low data.D (copy data.a) 1179 2 6 :=
  (Accounts.join piece1179 piece1180 rfl)

#print axioms group37
end Erdos1020.Pocket.Fast.K5
