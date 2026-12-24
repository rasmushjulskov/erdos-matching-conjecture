import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1100 : Batch := [
  [(74,21,362487922416639651832200000), (488,3,-362487922416639651832200000)],
  [(59,62,241658614944426434554800000), (512,3,-362487922416639651832200000)],
  [(81,20,241658614944426434554800000), (520,1,-362487922416639651832200000)],
  [(73,11,333195969090042508249800000), (66,43,241658614944426434554800000), (514,3,-362487922416639651832200000)]]

theorem piece1100 : Accounts 4 3 .low data.D (copy data.a) 1100 4 9 := by
  apply Accounts.of_piece (l := part1100)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1104 : Batch := [
  [(95,3,333195969090042508249800000), (84,14,241658614944426434554800000), (521,1,-362487922416639651832200000)],
  [(73,12,908716279336479567954000000), (66,44,32953447492421786530200000), (522,1,-362487922416639651832200000)],
  [(95,4,908716279336479567954000000), (84,15,32953447492421786530200000), (523,1,-362487922416639651832200000)]]

theorem piece1104 : Accounts 4 3 .low data.D (copy data.a) 1104 3 9 := by
  apply Accounts.of_piece (l := part1104)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group22 : Accounts 4 3 .low data.D (copy data.a) 1100 7 18 :=
  (Accounts.join piece1100 piece1104 rfl)

#print axioms group22
end Erdos1020.Pocket.Fast.K5
