import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX11

/-! The queue entries from slot 48 on of the low region at the rank 11, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X11
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 11 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3435, .horizontal 11 ⟨49,1536,21,512⟩, 0x9b3dcda4511b650f0401be5d4d8785abe8bc79d0ae5bb6a0466a5cddd3d0eea6),
  (3454, .horizontal 11 ⟨1,35,1,33⟩, 0x5632b94f6ed3b53ec7c2f0a070f18494414dd123872ebd219d9a5aecb7c9df3a),
  (3468, .horizontal 11 ⟨49,2112,59,2112⟩, 0x59c747e949ecde701440885d3dee1ffdd20c7af03252b993a8c9ebc09300d3d9),
  (3482, .horizontal 11 ⟨1,48,1,44⟩, 0x40c4e81c6ae8961cad78fb9fa4966ce2ed4fc42386b84e9fe6a2adf5a65e628b),
  (3501, .horizontal 11 ⟨1,54,1,49⟩, 0x941a0bcbd758b092429a0a34d2266978a575b28b00751ff6b2162deefe4b27f6),
  (3517, .horizontal 11 ⟨19,1568,29,1568⟩, 0xf1939e347717da5e183ec2cc87b43610e9f6409ea8551eead63f78c3f34a37ee),
  (3539, .horizontal 11 ⟨1,98,1,83⟩, 0xfb28bb097803951258806d9d9a2690d16a717ed9279f11b33ebcd3f84335dedb),
  (3558, .fixed 24 11, 0x4cd594bd7234edcc9c2c000b617dac3f599b8398084cd8242a0d7839dac5e01a),
  (3583, .fixed 32 11, 0xc286776f36012fce5659527b36f74aaf829dc14c7e33cc385466db8ac7d1eacf)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 11 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X11
