import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX3

/-! The queue entries from slot 48 on of the low region at the rank 3, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X3
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 3 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (48, .fixed 25 3, 0x86546dcc75238a8569f292342cd130edd61dbe4a122a76a2062657b363a5755f),
  (223, .horizontal 3 ⟨13,384,5,128⟩, 0xfb07684ff39f55ea9be8355dcbd2e59d9f6f7abde884e3d079049d072346da23),
  (225, .horizontal 3 ⟨1,32,1,30⟩, 0xf5acdbe7cf0d99fc0771174cf3b765b8ddb860538e3c63c26899af7408a36a66),
  (227, .horizontal 3 ⟨1,48,1,33⟩, 0x06ed2950390068b13755a231db51ee78fca8064a5e10c0a4c83550d9c543ebe0),
  (229, .horizontal 3 ⟨1,65,1,49⟩, 0x7d66bf2e8b9fc564507f42f72ba5703dbf3e0af2aa30906fdf854f598ce458e8),
  (233, .horizontal 3 ⟨1,98,1,66⟩, 0x295b341179a8d11174c81adf5a83e82956be98151286597313869e75bc4bc1ef)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 3 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X3
