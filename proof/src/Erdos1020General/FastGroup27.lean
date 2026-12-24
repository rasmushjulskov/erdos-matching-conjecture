import Erdos1020General.FastChain0
import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1124 : Batch := [
  [(84,18,35081955753778029381012000000), (93,5,46775941005037372508016000000), (89,8,-16962703880947618601808000000), (96,2,-10177622328568571161084800000), (69,8,-2120337985118452325226000000), (91,34,2669229246886164708946200000), (533,2,-362487922416639651832200000)]]

theorem piece1124 : Accounts 4 3 .low data.D (copy data.a) 1124 1 7 := by
  apply Accounts.of_piece (l := part1124)
  · unfold delivers
    rw [final_rows step0_0]
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group27 : Accounts 4 3 .low data.D (copy data.a) 1124 1 7 :=
  piece1124

#print axioms group27
end Erdos1020.Pocket.Fast.K5
