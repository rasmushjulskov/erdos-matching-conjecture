import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1154 : Batch := [
  [(60,51,143087337796041967828500000), (66,48,-143087337796041967828500000)],
  [(66,49,-242011917013058636944500000), (291,14,229724856181738709391600000)],
  [(84,19,-242011917013058636944500000), (309,18,229724856181738709391600000)],
  [(66,50,59553405595737199446300000), (82,14,-59553405595737199446300000), (68,16,-242011917013058636944500000), (381,6,229724856181738709391600000)]]

theorem piece1154 : Accounts 4 3 .low data.D (copy data.a) 1154 4 10 := by
  apply Accounts.of_piece (l := part1154)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1158 : Batch := [
  [(84,20,59553405595737199446300000), (83,12,-59553405595737199446300000), (94,3,-242011917013058636944500000), (394,6,229724856181738709391600000)],
  [(66,51,362487922416639651832200000), (542,1,-362487922416639651832200000)],
  [(84,21,362487922416639651832200000), (543,1,-362487922416639651832200000)]]

theorem piece1158 : Accounts 4 3 .low data.D (copy data.a) 1158 3 8 := by
  apply Accounts.of_piece (l := part1158)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1161 : Batch := [
  [(84,22,908716279336479567954000000), (69,10,32953447492421786530200000), (544,1,-362487922416639651832200000)],
  [(63,27,143087337796041967828500000), (68,17,-143087337796041967828500000)],
  [(69,11,143087337796041967828500000), (92,6,-143087337796041967828500000)]]

theorem piece1161 : Accounts 4 3 .low data.D (copy data.a) 1161 3 7 := by
  apply Accounts.of_piece (l := part1161)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group32 : Accounts 4 3 .low data.D (copy data.a) 1154 10 25 :=
  (Accounts.join piece1154 (Accounts.join piece1158 piece1161 rfl) rfl)

#print axioms group32
end Erdos1020.Pocket.Fast.K5
