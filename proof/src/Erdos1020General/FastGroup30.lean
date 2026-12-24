import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1130 : Batch := [
  [(53,63,59553405595737199446300000), (59,64,-59553405595737199446300000), (55,29,-242011917013058636944500000), (137,38,229724856181738709391600000)]]

theorem piece1130 : Accounts 4 3 .low data.D (copy data.a) 1130 1 4 := by
  apply Accounts.of_piece (l := part1130)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1131 : Batch := [
  [(55,30,59553405595737199446300000), (62,18,-59553405595737199446300000), (63,21,-242011917013058636944500000), (147,25,229724856181738709391600000)]]

theorem piece1131 : Accounts 4 3 .low data.D (copy data.a) 1131 1 4 := by
  apply Accounts.of_piece (l := part1131)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1132 : Batch := [
  [(13,69,-47214566374786965194040000), (12,88,47214566374786965194040000), (536,1,-362487922416639651832200000)]]

theorem piece1132 : Accounts 4 3 .low data.D (copy data.a) 1132 1 3 := by
  apply Accounts.of_piece (l := part1132)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1133 : Batch := [
  [(13,70,-19079344753123233729150000), (12,89,38158689506246467458300000), (24,36,-19079344753123233729150000), (23,7,-242011917013058636944500000), (414,2,250608934016442228427200000)]]

theorem piece1133 : Accounts 4 3 .low data.D (copy data.a) 1133 1 5 := by
  apply Accounts.of_piece (l := part1133)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1134 : Batch := [
  [(12,90,143087337796041967828500000), (24,37,-143087337796041967828500000)],
  [(53,64,143087337796041967828500000), (59,65,-143087337796041967828500000)]]

theorem piece1134 : Accounts 4 3 .low data.D (copy data.a) 1134 2 4 := by
  apply Accounts.of_piece (l := part1134)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1136 : Batch := [
  [(59,66,-242011917013058636944500000), (202,18,229724856181738709391600000)],
  [(81,25,-242011917013058636944500000), (284,20,229724856181738709391600000)]]

theorem piece1136 : Accounts 4 3 .low data.D (copy data.a) 1136 2 4 := by
  apply Accounts.of_piece (l := part1136)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group30 : Accounts 4 3 .low data.D (copy data.a) 1130 8 24 :=
  (Accounts.join (Accounts.join piece1130 (Accounts.join piece1131 piece1132 rfl) rfl) (Accounts.join piece1133 (Accounts.join piece1134 piece1136 rfl) rfl) rfl)

#print axioms group30
end Erdos1020.Pocket.Fast.K5
