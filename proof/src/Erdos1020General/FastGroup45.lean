import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1749 : Batch := [
  [(81,48,1211621705781972757272000000), (79,48,-43937929989895715373600000), (341,17,-362487922416639651832200000)],
  [(66,57,848135194047380930090400000), (62,22,484648682312789102908800000), (61,59,-43937929989895715373600000), (373,5,-362487922416639651832200000)],
  [(84,38,848135194047380930090400000), (93,16,484648682312789102908800000), (89,22,-43937929989895715373600000), (386,11,-362487922416639651832200000)]]

theorem piece1749 : Accounts 4 3 .low data.D (copy data.a) 1749 3 11 := by
  apply Accounts.of_piece (l := part1749)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1752 : Batch := [
  [(66,58,1817432558672959135908000000), (62,23,1211621705781972757272000000), (61,60,-395441369909061438362400000), (399,3,-362487922416639651832200000)],
  [(84,39,1817432558672959135908000000), (93,17,1211621705781972757272000000), (89,23,-395441369909061438362400000), (400,9,-362487922416639651832200000)],
  [(89,24,3392540776189523720361600000), (96,15,6785081552379047440723200000), (69,28,4240675970236904650452000000), (91,50,-2504462009424055776295200000), (401,6,-362487922416639651832200000)]]

theorem piece1752 : Accounts 4 3 .low data.D (copy data.a) 1752 3 13 := by
  apply Accounts.of_piece (l := part1752)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1755 : Batch := [
  [(13,99,143087337796041967828500000), (12,115,219400584620597684003700000)],
  [(33,64,-362487922416639651832200000)],
  [(53,97,263627579939374292241600000), (120,37,-362487922416639651832200000)],
  [(55,54,219689649949478576868000000), (251,27,-362487922416639651832200000)],
  [(55,55,263627579939374292241600000), (258,29,-362487922416639651832200000)]]

theorem piece1755 : Accounts 4 3 .low data.D (copy data.a) 1755 5 9 := by
  apply Accounts.of_piece (l := part1755)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1760 : Batch := [
  [(53,98,285596544934322149928400000), (137,40,-362487922416639651832200000)],
  [(55,56,285596544934322149928400000), (147,27,-362487922416639651832200000)],
  [(13,100,-47214566374786965194040000), (12,116,47214566374786965194040000), (23,9,-362487922416639651832200000)],
  [(414,4,-362487922416639651832200000)],
  [(12,117,143087337796041967828500000), (24,41,219400584620597684003700000)]]

theorem piece1760 : Accounts 4 3 .low data.D (copy data.a) 1760 5 10 := by
  apply Accounts.of_piece (l := part1760)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1765 : Batch := [
  [(53,99,143087337796041967828500000), (59,81,219400584620597684003700000)],
  [(202,20,-362487922416639651832200000)],
  [(284,22,-362487922416639651832200000)],
  [(59,82,285596544934322149928400000), (210,18,-362487922416639651832200000)],
  [(81,49,285596544934322149928400000), (314,14,-362487922416639651832200000)],
  [(59,83,263627579939374292241600000), (205,17,-362487922416639651832200000)]]

theorem piece1765 : Accounts 4 3 .low data.D (copy data.a) 1765 6 10 := by
  apply Accounts.of_piece (l := part1765)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1771 : Batch := [
  [(81,50,263627579939374292241600000), (311,15,-362487922416639651832200000)]]

theorem piece1771 : Accounts 4 3 .low data.D (copy data.a) 1771 1 2 := by
  apply Accounts.of_piece (l := part1771)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group45 : Accounts 4 3 .low data.D (copy data.a) 1749 23 55 :=
  (Accounts.join (Accounts.join piece1749 (Accounts.join piece1752 piece1755 rfl) rfl) (Accounts.join piece1760 (Accounts.join piece1765 piece1771 rfl) rfl) rfl)

#print axioms group45
end Erdos1020.Pocket.Fast.K5
