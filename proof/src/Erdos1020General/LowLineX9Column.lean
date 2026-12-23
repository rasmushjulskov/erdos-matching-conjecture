import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX9

/-! The queue entries from slot 48 on of the low region at the rank 9, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X9
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 9 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3433, .horizontal 9 ⟨25,768,31,768⟩, 0x1f737fc47d3f2c7dd1e00303cbd735b9c6daa3d09c1c75380f7e73615a0b9f19),
  (3452, .horizontal 9 ⟨1,48,1,33⟩, 0x603a92551cf06102bae10a2c59d424b69bb20b2789c5fbfe564e2c79c550ebb3),
  (3499, .horizontal 9 ⟨1,54,1,49⟩, 0xf52bd9c635e20d8f8f776e72a4a07f8b7f5e8f0c47d98e4c416777607b352b2f),
  (3515, .horizontal 9 ⟨19,1568,29,1568⟩, 0x59c9e1802b75968a9a9f7f58f43068136947925b3fff836dcd7cd38aa80d71f3),
  (3537, .horizontal 9 ⟨1,98,1,83⟩, 0x6322de9b70c142edb0bdcff28bd7ce82a0b1c9dba8a32dc3e4bae7357be6dd95),
  (3556, .fixed 24 9, 0xd67310545fb9746b98f2591282f7491a70005bf4e254a793c8a02b115982ce2b),
  (3575, .fixed 31 9, 0x0ad8efaa06bc4382240b437c8502e7eec8dfffda2037b858e2d81e79992c4360),
  (3581, .fixed 32 9, 0xe0be1f0bed3a92610163e1f55cc5c56444f214e53f67057cf2615a3e7879cb5f)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 9 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X9
