import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1126 : Batch := [
  [(53,61,-242011917013058636944500000), (33,54,229724856181738709391600000)]]

theorem piece1126 : Accounts 4 3 .low data.D (copy data.a) 1126 1 2 := by
  apply Accounts.of_piece (l := part1126)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1127 : Batch := [
  [(53,62,362487922416639651832200000), (167,6,-362487922416639651832200000)]]

theorem piece1127 : Accounts 4 3 .low data.D (copy data.a) 1127 1 2 := by
  apply Accounts.of_piece (l := part1127)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1128 : Batch := [
  [(55,27,241658614944426434554800000), (534,1,-362487922416639651832200000)]]

theorem piece1128 : Accounts 4 3 .low data.D (copy data.a) 1128 1 2 := by
  apply Accounts.of_piece (l := part1128)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1129 : Batch := [
  [(55,28,362487922416639651832200000), (535,1,-362487922416639651832200000)]]

theorem piece1129 : Accounts 4 3 .low data.D (copy data.a) 1129 1 2 := by
  apply Accounts.of_piece (l := part1129)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group29 : Accounts 4 3 .low data.D (copy data.a) 1126 4 8 :=
  (Accounts.join (Accounts.join piece1126 piece1127 rfl) (Accounts.join piece1128 piece1129 rfl) rfl)

#print axioms group29
end Erdos1020.Pocket.Fast.K5
