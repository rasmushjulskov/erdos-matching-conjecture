import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1772 : Batch := [
  [(81,51,363486511734591827181600000), (63,47,131813789969687146120800000), (358,19,-362487922416639651832200000)],
  [(55,57,143087337796041967828500000), (62,24,219400584620597684003700000)],
  [(26,118,143087337796041967828500000), (25,117,219400584620597684003700000)],
  [(165,41,-362487922416639651832200000)],
  [(60,83,263627579939374292241600000), (206,41,-362487922416639651832200000)]]

theorem piece1772 : Accounts 4 3 .low data.D (copy data.a) 1772 5 10 := by
  apply Accounts.of_piece (l := part1772)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1777 : Batch := [
  [(63,48,219689649949478576868000000), (356,25,-362487922416639651832200000)],
  [(63,49,263627579939374292241600000), (363,23,-362487922416639651832200000)],
  [(60,84,285596544934322149928400000), (211,38,-362487922416639651832200000)],
  [(63,50,285596544934322149928400000), (216,24,-362487922416639651832200000)],
  [(26,119,-47214566374786965194040000), (25,118,47214566374786965194040000), (417,5,-362487922416639651832200000)]]

theorem piece1777 : Accounts 4 3 .low data.D (copy data.a) 1777 5 11 := by
  apply Accounts.of_piece (l := part1777)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1782 : Batch := [
  [(418,4,-362487922416639651832200000)],
  [(25,119,143087337796041967828500000), (71,36,219400584620597684003700000)],
  [(60,85,143087337796041967828500000), (66,59,219400584620597684003700000)],
  [(291,16,-362487922416639651832200000)],
  [(309,20,-362487922416639651832200000)],
  [(66,60,285596544934322149928400000), (381,8,-362487922416639651832200000)]]

theorem piece1782 : Accounts 4 3 .low data.D (copy data.a) 1782 6 9 := by
  apply Accounts.of_piece (l := part1782)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1788 : Batch := [
  [(84,40,285596544934322149928400000), (394,8,-362487922416639651832200000)],
  [(66,61,263627579939374292241600000), (377,7,-362487922416639651832200000)],
  [(84,41,263627579939374292241600000), (390,9,-362487922416639651832200000)],
  [(84,42,363486511734591827181600000), (69,29,131813789969687146120800000), (409,17,-362487922416639651832200000)],
  [(63,51,143087337796041967828500000), (68,19,219400584620597684003700000)]]

theorem piece1788 : Accounts 4 3 .low data.D (copy data.a) 1788 5 11 := by
  apply Accounts.of_piece (l := part1788)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1793 : Batch := [
  [(69,30,143087337796041967828500000), (92,8,219400584620597684003700000)],
  [(0,169,143087337796041967828500000), (46,51,219400584620597684003700000)]]

theorem piece1793 : Accounts 4 3 .low data.D (copy data.a) 1793 2 4 := by
  apply Accounts.of_piece (l := part1793)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group46 : Accounts 4 3 .low data.D (copy data.a) 1772 23 45 :=
  (Accounts.join (Accounts.join piece1772 piece1777 rfl) (Accounts.join piece1782 (Accounts.join piece1788 piece1793 rfl) rfl) rfl)

#print axioms group46
end Erdos1020.Pocket.Fast.K5
