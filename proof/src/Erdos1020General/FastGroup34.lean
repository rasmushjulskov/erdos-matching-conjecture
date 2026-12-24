import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1172 : Batch := [
  [(53,65,2423243411563945514544000000), (54,55,-285596544934322149928400000), (459,6,-362487922416639651832200000)]]

theorem piece1172 : Accounts 4 3 .low data.D (copy data.a) 1172 1 3 := by
  apply Accounts.of_piece (l := part1172)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1173 : Batch := [
  [(74,25,2505853982412716384358000000), (60,52,1817432558672959135908000000), (55,32,1817432558672959135908000000), (56,62,-626115502356013944073800000), (460,6,-362487922416639651832200000)]]

theorem piece1173 : Accounts 4 3 .low data.D (copy data.a) 1173 1 5 := by
  apply Accounts.of_piece (l := part1173)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1174 : Batch := [
  [(52,56,908716279336479567954000000), (26,82,32953447492421786530200000), (242,13,-362487922416639651832200000)]]

theorem piece1174 : Accounts 4 3 .low data.D (copy data.a) 1174 1 3 := by
  apply Accounts.of_piece (l := part1174)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1175 : Batch := [
  [(53,66,2423243411563945514544000000), (54,56,-285596544934322149928400000), (459,7,-362487922416639651832200000)]]

theorem piece1175 : Accounts 4 3 .low data.D (copy data.a) 1175 1 3 := by
  apply Accounts.of_piece (l := part1175)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group34 : Accounts 4 3 .low data.D (copy data.a) 1172 4 14 :=
  (Accounts.join (Accounts.join piece1172 piece1173 rfl) (Accounts.join piece1174 piece1175 rfl) rfl)

#print axioms group34
end Erdos1020.Pocket.Fast.K5
