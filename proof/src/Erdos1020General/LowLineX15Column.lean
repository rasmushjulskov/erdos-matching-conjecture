import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX15

/-! The queue entries from slot 48 on of the low region at the rank 15, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X15
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 15 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3439, .horizontal 15 ⟨49,1536,21,512⟩, 0x19b3d7f4c63cdac87ea180227dccdbcbf2a66b69095932d6081bf865e6f5861e),
  (3458, .horizontal 15 ⟨1,35,1,33⟩, 0x386a4251d574f9efc194566add8f06b9ba9ba02c8f02c5955e03459eaed29a95),
  (3472, .horizontal 15 ⟨49,2112,59,2112⟩, 0xf4bc8ebf9dae2dc567df5f065e45d6b2e685327d44e43e0a00415d04b979c923),
  (3486, .horizontal 15 ⟨1,48,1,44⟩, 0x1858b6ce249416f075cbfa354675c7e05cd6a0ec29348ec2dbcb677e810d0088),
  (3505, .horizontal 15 ⟨1,54,1,49⟩, 0xf76b18d5df8cab3d85414ee2eb91c2c7920e0ddf49b8ac77cce4f8178d9d2b39),
  (3521, .horizontal 15 ⟨19,1568,29,1568⟩, 0x7ff6130aa9137c34e5ba28d0ffdae6239d441aa189ff1971844c93a457dc177b),
  (3543, .horizontal 15 ⟨1,98,1,83⟩, 0x81118f693b1880c4ea6364803240009585a79151067ec7a9b2dddeeaa3df778b),
  (3562, .fixed 24 15, 0x0e8b0f5c2101f2248b3411574cdda57dfdd4daf458cd69accb4fc9d0c634f35c),
  (3587, .fixed 32 15, 0xdccf83fb42d2b5afe937a59f14094f1a4bb62e577613e1dfefa26d34925263a0)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 15 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X15
