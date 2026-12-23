import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX17

/-! The queue entries from slot 48 on of the low region at the rank 17, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X17
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 17 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3441, .horizontal 17 ⟨49,1536,21,512⟩, 0x3779ff9b327011b3f2512b8f0def5dff08815bb5536426ec454d13e79c3947e8),
  (3460, .horizontal 17 ⟨1,35,1,33⟩, 0x6986c0be3a6bc4102aa53a3723bb3d17aa5bde1d84f7b840d0ebce6a757b2243),
  (3474, .horizontal 17 ⟨49,2112,59,2112⟩, 0x0fd483bc7f403e95600f6425f135f167de9c239d5f1be7f99273d575e833d0af),
  (3488, .horizontal 17 ⟨1,48,1,44⟩, 0x1579665b3ce658a666a9186ea8bd8d16ed340b584adca805767006e2fe483aec),
  (3507, .horizontal 17 ⟨1,54,1,49⟩, 0x517e033bd2441219abec1977e658b76091e844efbda735f670b8c1a6b4c40daa),
  (3523, .horizontal 17 ⟨19,1568,29,1568⟩, 0xb21913674fc75ed30cb725d72725a13a6101fc389a1cc5bd209ccb258d464c83),
  (3545, .horizontal 17 ⟨1,98,1,83⟩, 0xf011cd3412bc3f691ad5d33637f8d1c557f1641982a7f83a241f1abd2aed8406),
  (3564, .fixed 24 17, 0x2bc347208cdbbd6eda52f30615e1ccfb26cf8565350ea63eef347c9404cadf9a),
  (3589, .fixed 32 17, 0xa348a4c4194c5213abae3aed40fa1138b0377b61e90936d78a3f6477ba492908)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 17 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X17
