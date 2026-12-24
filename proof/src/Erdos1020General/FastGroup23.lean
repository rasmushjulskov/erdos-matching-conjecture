import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1107 : Batch := [
  [(52,51,908716279336479567954000000), (26,74,32953447492421786530200000), (242,10,-362487922416639651832200000)],
  [(53,59,2423243411563945514544000000), (54,53,-285596544934322149928400000), (459,5,-362487922416639651832200000)],
  [(74,22,2505853982412716384358000000), (60,45,1817432558672959135908000000), (55,25,1817432558672959135908000000), (56,60,-626115502356013944073800000), (460,5,-362487922416639651832200000)]]

theorem piece1107 : Accounts 4 3 .low data.D (copy data.a) 1107 3 11 := by
  apply Accounts.of_piece (l := part1107)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1110 : Batch := [
  [(81,21,17540977876889014690506000000), (79,22,-2544405582142142790271200000), (63,18,2120337985118452325226000000), (86,38,-417410334904009296049200000), (524,2,-362487922416639651832200000)],
  [(81,22,4176423304021193973930000000), (79,23,1120750077848324800476600000), (63,19,2423243411563945514544000000), (86,39,-626115502356013944073800000), (525,3,-362487922416639651832200000)]]

theorem piece1110 : Accounts 4 3 .low data.D (copy data.a) 1110 2 10 := by
  apply Accounts.of_piece (l := part1110)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1112 : Batch := [
  [(74,23,501170796482543276871600000), (60,46,1605398760161113903385400000), (55,26,969297364625578205817600000), (56,61,-285596544934322149928400000), (462,6,-362487922416639651832200000)],
  [(81,23,501170796482543276871600000), (79,24,1453946046938367308726400000), (63,20,1120750077848324800476600000), (86,40,-285596544934322149928400000), (526,3,-362487922416639651832200000)]]

theorem piece1112 : Accounts 4 3 .low data.D (copy data.a) 1112 2 10 := by
  apply Accounts.of_piece (l := part1112)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group23 : Accounts 4 3 .low data.D (copy data.a) 1107 7 31 :=
  (Accounts.join piece1107 (Accounts.join piece1110 piece1112 rfl) rfl)

#print axioms group23
end Erdos1020.Pocket.Fast.K5
