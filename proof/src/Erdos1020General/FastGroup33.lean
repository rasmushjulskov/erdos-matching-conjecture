import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1164 : Batch := [
  [(0,162,143087337796041967828500000), (46,41,-143087337796041967828500000)]]

theorem piece1164 : Accounts 4 3 .low data.D (copy data.a) 1164 1 2 := by
  apply Accounts.of_piece (l := part1164)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1165 : Batch := [
  [(4,64,-242011917013058636944500000), (5,37,229724856181738709391600000)]]

theorem piece1165 : Accounts 4 3 .low data.D (copy data.a) 1165 1 2 := by
  apply Accounts.of_piece (l := part1165)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1166 : Batch := [
  [(4,65,362487922416639651832200000), (124,16,-362487922416639651832200000)]]

theorem piece1166 : Accounts 4 3 .low data.D (copy data.a) 1166 1 2 := by
  apply Accounts.of_piece (l := part1166)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1167 : Batch := [
  [(4,66,362487922416639651832200000), (124,17,-362487922416639651832200000)]]

theorem piece1167 : Accounts 4 3 .low data.D (copy data.a) 1167 1 2 := by
  apply Accounts.of_piece (l := part1167)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1168 : Batch := [
  [(13,71,241658614944426434554800000), (161,12,-362487922416639651832200000)]]

theorem piece1168 : Accounts 4 3 .low data.D (copy data.a) 1168 1 2 := by
  apply Accounts.of_piece (l := part1168)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1169 : Batch := [
  [(52,54,908716279336479567954000000), (26,80,32953447492421786530200000), (242,11,-362487922416639651832200000)]]

theorem piece1169 : Accounts 4 3 .low data.D (copy data.a) 1169 1 3 := by
  apply Accounts.of_piece (l := part1169)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1170 : Batch := [
  [(13,72,241658614944426434554800000), (161,13,-362487922416639651832200000)]]

theorem piece1170 : Accounts 4 3 .low data.D (copy data.a) 1170 1 2 := by
  apply Accounts.of_piece (l := part1170)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1171 : Batch := [
  [(52,55,908716279336479567954000000), (26,81,32953447492421786530200000), (242,12,-362487922416639651832200000)]]

theorem piece1171 : Accounts 4 3 .low data.D (copy data.a) 1171 1 3 := by
  apply Accounts.of_piece (l := part1171)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group33 : Accounts 4 3 .low data.D (copy data.a) 1164 8 18 :=
  (Accounts.join (Accounts.join (Accounts.join piece1164 piece1165 rfl) (Accounts.join piece1166 piece1167 rfl) rfl) (Accounts.join (Accounts.join piece1168 piece1169 rfl) (Accounts.join piece1170 piece1171 rfl) rfl) rfl)

#print axioms group33
end Erdos1020.Pocket.Fast.K5
