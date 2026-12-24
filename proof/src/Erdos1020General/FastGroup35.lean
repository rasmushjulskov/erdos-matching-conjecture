import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1176 : Batch := [
  [(74,26,2505853982412716384358000000), (60,53,1817432558672959135908000000), (55,33,1817432558672959135908000000), (56,63,-626115502356013944073800000), (460,7,-362487922416639651832200000)]]

theorem piece1176 : Accounts 4 3 .low data.D (copy data.a) 1176 1 5 := by
  apply Accounts.of_piece (l := part1176)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1177 : Batch := [
  [(81,29,17540977876889014690506000000), (79,26,-2544405582142142790271200000), (63,28,2120337985118452325226000000), (86,41,-417410334904009296049200000), (524,3,-362487922416639651832200000)]]

theorem piece1177 : Accounts 4 3 .low data.D (copy data.a) 1177 1 5 := by
  apply Accounts.of_piece (l := part1177)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group35 : Accounts 4 3 .low data.D (copy data.a) 1176 2 10 :=
  (Accounts.join piece1176 piece1177 rfl)

#print axioms group35
end Erdos1020.Pocket.Fast.K5
