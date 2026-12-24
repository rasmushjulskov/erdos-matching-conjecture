import Erdos1020General.FastChain0
import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1178 : Batch := [
  [(84,23,35081955753778029381012000000), (93,7,46775941005037372508016000000), (89,9,-16962703880947618601808000000), (96,3,-10177622328568571161084800000), (69,12,-2120337985118452325226000000), (91,35,2669229246886164708946200000), (533,3,-362487922416639651832200000)]]

theorem piece1178 : Accounts 4 3 .low data.D (copy data.a) 1178 1 7 := by
  apply Accounts.of_piece (l := part1178)
  · unfold delivers
    rw [final_rows step0_0]
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group36 : Accounts 4 3 .low data.D (copy data.a) 1178 1 7 :=
  piece1178

#print axioms group36
end Erdos1020.Pocket.Fast.K5
