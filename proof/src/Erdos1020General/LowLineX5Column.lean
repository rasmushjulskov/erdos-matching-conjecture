import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX5

/-! The queue entries from slot 48 on of the low region at the rank 5, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X5
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 5 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3446, .horizontal 5 ⟨17,512,61,1536⟩, 0x6264cbf17f255c0107f294c1ab6a59bee8abc7b6f4e90a152e734c1ef13ce935),
  (3448, .horizontal 5 ⟨1,48,1,33⟩, 0x3304d61b7cda344088f52db2069169353296810300caf0d5cdc79137d71460f0),
  (3495, .horizontal 5 ⟨1,55,1,49⟩, 0x16055e0ba62df3ff51f4bcfe454dd37c5819224d6c8b0785430f78de937b925f),
  (3530, .horizontal 5 ⟨5,392,1,56⟩, 0xbe344859ce6620107177b783dc668fd555278ad9594b03e3b6940ea45cbad380),
  (3533, .horizontal 5 ⟨1,98,1,79⟩, 0xa02afc6a7c343f44041adb01151df44e9757151fb00ecaec013e6700e61d0c42),
  (3552, .fixed 24 5, 0xc7927504b3a098fc1b013c6f82ee93932a8723ff7d50295a541ec816f29bacb4),
  (3569, .fixed 25 5, 0x3b4ea23a6ea007cc77a6f605cbf3674e71916b31a38e7c2b42735c87a32be4e0),
  (3571, .fixed 31 5, 0xe54df9876d31eb5885678fd30face26e1b2a4eedc018940cd49a1e606a68ad61),
  (3577, .fixed 32 5, 0xa2d2174fb095d3d9d8fd2f2bcdbac8708b33c00573d69e63243282d657db1093)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 5 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X5
