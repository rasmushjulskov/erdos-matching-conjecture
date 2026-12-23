import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX14

/-! The queue entries from slot 48 on of the low region at the rank 14, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X14
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 14 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3438, .horizontal 14 ⟨49,1536,21,512⟩, 0xd5b7110df1474aa3487fda984a6e8e1c7733cd177d3bd10f1abbb2aea91ff1a7),
  (3457, .horizontal 14 ⟨1,35,1,33⟩, 0x1ebb56382901d4b6bba14ad22b4fbaf4c74d0fa40fcf093e7c3e6980ef0a4174),
  (3471, .horizontal 14 ⟨49,2112,59,2112⟩, 0x41d6ff9f63c44c0c4d7147c0cfe0f386598979f14e25c5db27c543aa5d819eb5),
  (3485, .horizontal 14 ⟨1,48,1,44⟩, 0x21cd6ca37d39f836748bc0e7e7ff3a794807ad37b7fd71543ee10d9f22127e80),
  (3504, .horizontal 14 ⟨1,54,1,49⟩, 0x0f5aa75e25c07ef6aca571e31c36555c7395a80581e124c4c4e788884386d248),
  (3520, .horizontal 14 ⟨19,1568,29,1568⟩, 0x4e3364dbeac94a98dca70750b0c9f0bb7405c75a5971c5e0323019076eec63fa),
  (3542, .horizontal 14 ⟨1,98,1,83⟩, 0x9b38644a8f3fbcb8d0cf4b4a0b07d8d9292ecbd4cb439f814df2b70ae1378005),
  (3561, .fixed 24 14, 0x41e1ed3d38849577af89a4ca72683dd256538dc3de3f9255f2ddb7d8ec16cdd5),
  (3586, .fixed 32 14, 0xe5301203ae621d35de5ef4aeaca20eb657061312e9732ec0d170ef9dff99aaad)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 14 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X14
