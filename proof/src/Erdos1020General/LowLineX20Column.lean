import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX20

/-! The queue entries from slot 48 on of the low region at the rank 20, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X20
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 20 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3430, .horizontal 20 ⟨1,32,1,24⟩, 0x78ffe07914052ee8c3a1ba52f932b306015849fa9818b44a7bf6ebf28c558e94),
  (3463, .horizontal 20 ⟨1,35,1,33⟩, 0x7baaf4c598bbdae384642dcf9a6ecb522ef553d0e32bbef8d93a8bf9c1f69029),
  (3477, .horizontal 20 ⟨49,2112,59,2112⟩, 0x1a2347a7956ad1dc601d2ae4c0a4b226317900849c568be28b3d6a86149bb8a4),
  (3491, .horizontal 20 ⟨1,48,1,44⟩, 0xab9d3439df04795e02fa8a7a3dd89d5eb85e485b94601f3c2c0b8723cb340d0d),
  (3510, .horizontal 20 ⟨1,54,1,49⟩, 0xde78fec0c5c70a0dc9e182ef09521db4a47c163d232c8271e8f040a496487704),
  (3526, .horizontal 20 ⟨19,1568,29,1568⟩, 0x93c2794c4fd347b260d848c90b931e09c5ec228d56b8eb63537515064b5011ef),
  (3548, .horizontal 20 ⟨1,98,1,83⟩, 0x6f9893be4b7f7f82766918c6d51e2df013377edbca1a73df0d7eef817bbb8935)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 20 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X20
