import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1138 : Batch := [
  [(59,67,59553405595737199446300000), (65,18,-59553405595737199446300000), (62,19,-242011917013058636944500000), (210,16,229724856181738709391600000)],
  [(81,26,59553405595737199446300000), (80,10,-59553405595737199446300000), (93,6,-242011917013058636944500000), (314,12,229724856181738709391600000)],
  [(59,68,362487922416639651832200000), (237,3,-362487922416639651832200000)]]

theorem piece1138 : Accounts 4 3 .low data.D (copy data.a) 1138 3 10 := by
  apply Accounts.of_piece (l := part1138)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1141 : Batch := [
  [(81,27,362487922416639651832200000), (537,1,-362487922416639651832200000)],
  [(81,28,908716279336479567954000000), (63,22,32953447492421786530200000), (538,1,-362487922416639651832200000)],
  [(55,31,143087337796041967828500000), (62,20,-143087337796041967828500000)],
  [(26,77,143087337796041967828500000), (25,90,-143087337796041967828500000)]]

theorem piece1141 : Accounts 4 3 .low data.D (copy data.a) 1141 4 9 := by
  apply Accounts.of_piece (l := part1141)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1145 : Batch := [
  [(60,48,-242011917013058636944500000), (165,39,229724856181738709391600000)],
  [(60,49,362487922416639651832200000), (238,3,-362487922416639651832200000)],
  [(63,23,241658614944426434554800000), (539,1,-362487922416639651832200000)],
  [(63,24,362487922416639651832200000), (540,1,-362487922416639651832200000)]]

theorem piece1145 : Accounts 4 3 .low data.D (copy data.a) 1145 4 8 := by
  apply Accounts.of_piece (l := part1145)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1149 : Batch := [
  [(60,50,59553405595737199446300000), (66,47,-59553405595737199446300000), (63,25,-242011917013058636944500000), (211,36,229724856181738709391600000)],
  [(63,26,59553405595737199446300000), (68,15,-59553405595737199446300000), (69,9,-242011917013058636944500000), (216,22,229724856181738709391600000)],
  [(26,78,-47214566374786965194040000), (25,91,47214566374786965194040000), (541,1,-362487922416639651832200000)]]

theorem piece1149 : Accounts 4 3 .low data.D (copy data.a) 1149 3 11 := by
  apply Accounts.of_piece (l := part1149)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1152 : Batch := [
  [(26,79,-19079344753123233729150000), (25,92,38158689506246467458300000), (71,30,-19079344753123233729150000), (417,3,-242011917013058636944500000), (418,2,250608934016442228427200000)],
  [(25,93,143087337796041967828500000), (71,31,-143087337796041967828500000)]]

theorem piece1152 : Accounts 4 3 .low data.D (copy data.a) 1152 2 7 := by
  apply Accounts.of_piece (l := part1152)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group31 : Accounts 4 3 .low data.D (copy data.a) 1138 16 45 :=
  (Accounts.join (Accounts.join piece1138 piece1141 rfl) (Accounts.join piece1145 (Accounts.join piece1149 piece1152 rfl) rfl) rfl)

#print axioms group31
end Erdos1020.Pocket.Fast.K5
