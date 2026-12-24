import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX23

/-! The queue entries from slot 48 on of the low region at the rank 23, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X23
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 23 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3445, .horizontal 23 ⟨49,1536,21,512⟩, 0x0c0c9b7f937dd45081c64b5f0c4717f2493586103f4ffe7ac9044d8e5d1abcc1),
  (3466, .horizontal 23 ⟨1,35,1,33⟩, 0x18ee26f3ad2593058c50049c58512a60d491b98d29015b9d30a796797e8a57d0),
  (3480, .horizontal 23 ⟨49,2112,59,2112⟩, 0x44a9ef9467d6e464fd78769e60d7b76585a28de3d304eb2bc15826b66ae189fc),
  (3494, .horizontal 23 ⟨1,48,1,44⟩, 0x2fb0789ca3553a2dc813673e89f70f929331bb056f526e98877d06dd9525e823),
  (3513, .horizontal 23 ⟨1,54,1,49⟩, 0x8f5dfd419754da4897feb0fed6142cf4a88d67f33c309fe753953bccb446ad19),
  (3529, .horizontal 23 ⟨19,1568,29,1568⟩, 0xc034fad9de3204ddf935bb432375b6d0df325844b14c07b6d260b09b0e8dd5ed),
  (3551, .horizontal 23 ⟨1,98,1,83⟩, 0x8458d3cfa1cce853781e4d3e2870e48991fe4004ef3077060f87b956855c8f6b),
  (3568, .fixed 24 23, 0xc32bb08a62adaa2ba04b7fb049faf2c59ab265280b9685ece905dde3a99eed06),
  (3593, .fixed 32 23, 0x60ed4ad7526c74e09f3b19c0dfd131a1a1a5f7e045cd87e6995f5fc22006abe4)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 23 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X23
