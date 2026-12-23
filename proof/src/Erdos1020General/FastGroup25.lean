import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1115 : Batch := [
  [(52,53,-652681482035710061614680000), (57,59,652681482035710061614680000), (41,54,1599340651632204039599040000), (37,46,-199917581454025504949880000), (33,53,932948713452119023099440000), (26,76,133634901541636771165890000), (25,88,-133634901541636771165890000), (115,43,-169161030461098504188360000), (118,37,36248792241663965183220000), (127,51,-18124396120831982591610000), (133,30,-144995168966655860732880000), (528,2,-362487922416639651832200000)]]

theorem piece1115 : Accounts 4 3 .low data.D (copy data.a) 1115 1 12 := by
  apply Accounts.of_piece (l := part1115)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1116 : Batch := [
  [(57,60,908716279336479567954000000), (25,89,32953447492421786530200000), (477,5,-362487922416639651832200000)],
  [(74,24,908716279336479567954000000), (60,47,32953447492421786530200000), (483,5,-362487922416639651832200000)],
  [(59,63,2423243411563945514544000000), (58,65,-285596544934322149928400000), (507,3,-362487922416639651832200000)]]

theorem piece1116 : Accounts 4 3 .low data.D (copy data.a) 1116 3 9 := by
  apply Accounts.of_piece (l := part1116)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1119 : Batch := [
  [(81,24,2423243411563945514544000000), (79,25,-285596544934322149928400000), (516,3,-362487922416639651832200000)],
  [(73,13,501170796482543276871600000), (66,45,1605398760161113903385400000), (62,16,969297364625578205817600000), (61,57,-285596544934322149928400000), (529,1,-362487922416639651832200000)]]

theorem piece1119 : Accounts 4 3 .low data.D (copy data.a) 1119 2 8 := by
  apply Accounts.of_piece (l := part1119)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1121 : Batch := [
  [(95,5,501170796482543276871600000), (84,16,1605398760161113903385400000), (93,3,969297364625578205817600000), (89,6,-285596544934322149928400000), (530,1,-362487922416639651832200000)],
  [(73,14,2505853982412716384358000000), (66,46,1817432558672959135908000000), (62,17,1817432558672959135908000000), (61,58,-626115502356013944073800000), (531,1,-362487922416639651832200000)]]

theorem piece1121 : Accounts 4 3 .low data.D (copy data.a) 1121 2 10 := by
  apply Accounts.of_piece (l := part1121)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group25 : Accounts 4 3 .low data.D (copy data.a) 1115 8 39 :=
  (Accounts.join (Accounts.join piece1115 piece1116 rfl) (Accounts.join piece1119 piece1121 rfl) rfl)

#print axioms group25
end Erdos1020.Pocket.Fast.K5
