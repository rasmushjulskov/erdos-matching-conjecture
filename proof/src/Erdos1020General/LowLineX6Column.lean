import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX6

/-! The queue entries from slot 48 on of the low region at the rank 6, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X6
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 6 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3447, .horizontal 6 ⟨17,512,61,1536⟩, 0x0c249efb003de57a9736ca412fd4adce4a92e312d19f67c57d3838137bdc90c2),
  (3449, .horizontal 6 ⟨1,48,1,33⟩, 0x32422d57df7a7f5f1b6044a5d3d08926c12d248ae187addd74aeaf27bf15deb4),
  (3496, .horizontal 6 ⟨1,55,1,49⟩, 0x22c4633350256589772b566ce2cad34430c9568abdc908f2729929f6ccb789c5),
  (3531, .horizontal 6 ⟨5,392,1,56⟩, 0x293cfffd57b03e6ad74259b075ce18c7531d43fcadc1ce9bb452a566c61b691e),
  (3534, .horizontal 6 ⟨1,98,1,79⟩, 0x67cc1a407b12783b6a6b66f6bcd449202bece67c1aa589dd3ee0a25a00ad75c7),
  (3553, .fixed 24 6, 0xd004a7ea38b0555decc61806cd38dc82dcd487ab6c485f25748a0d4843ef1314),
  (3570, .fixed 25 6, 0x5f735ad5c6276815c651720ae36f79e973904193aca291a5b0b617dfd9d09d88),
  (3572, .fixed 31 6, 0x37469b13afbfa90734835107b3429993c1d30bcefd3487181326b540c3e5f11f),
  (3578, .fixed 32 6, 0x0951eee764a85421a224e2b4758f69a6ff839ebbc8f5841084693cf56b9cd803)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 6 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X6
