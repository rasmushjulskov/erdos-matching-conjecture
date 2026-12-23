import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY14

/-! The open queue entries of the low region at the matching parameter 14, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y14
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 14 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (463, .fixed 14 5, 0x8e61120674188810abd378f3f453c16bcc7704aa853d5a9850c0c84f236bbdf1),
  (464, .fixed 14 6, 0x679985f72d8420e03f4bb55ac0d5536b2203301e78a5e835a5ae7762aba5e0ce),
  (465, .fixed 14 7, 0x5666996d9000f8437f54a306924b74608f1584f1d50e3b2b6f00c356ded0280f),
  (466, .fixed 14 8, 0x25a35fbfcd7f89c6543440d52343027fd481d13ed6308c5041e4c88cdde5be96),
  (467, .fixed 14 9, 0xb707b9196775159109c9a6493a76de2d98583fe6369af605ac4d213149ac21f8),
  (468, .fixed 14 10, 0x8d15dddfd81a2b8bc4ac74c27d7a2f664bfe7cfcfe8d01d82c4cfbb7c088410a),
  (469, .fixed 14 11, 0x1e03482e92692ad20a08c6941e34ddcf475f08aad8690cba4972d59a256fdc69),
  (470, .fixed 14 12, 0x2736287699948f612d93722df134fe0b1674358c15acce485217e925a1797c5b),
  (471, .fixed 14 13, 0x419a3ac39129406733f9e376e0d4f46f6b5dc2cffacddc71d26b6f4199cd6aa4),
  (472, .fixed 14 14, 0xd691154c04d519e167c679380e58a24f4652c8ba4f564db6277bd18c70429302),
  (473, .fixed 14 15, 0x2cb3dcb3fba5162a06d069932f0b0e627ad7864cb5a219a12d05889c6151f746),
  (474, .fixed 14 16, 0x54da87b8ecb765f7dc4d4ef6e58220419f48a3e520b647ad225356a67859ede8),
  (475, .fixed 14 17, 0x4b6ef93af40682e3c7d69bf78cce30f6b2a055f6104ad303d0c512519f9073fa),
  (476, .fixed 14 18, 0x1417816f96b3e5e2f4a96cf8212398fb4d2f1d73841495c701685edf099c0581),
  (477, .fixed 14 19, 0x6f9816293b88619227cbc2f3fa381b0a7adea5afb3f3a20e06284f70ed2d97a0),
  (478, .fixed 14 20, 0x27edac840b5751b849beb1f61f72f60304c5d72a3232c2ce173e75d115476f12),
  (479, .fixed 14 21, 0xee484210e1ebec214d06efcc598de95165ce20379da48905d9466fa48840a328),
  (480, .fixed 14 22, 0x38572e4ae5797ab88e8d9d51054c59f060d1f8ac28a666da59ee82361e7ac9d7),
  (481, .fixed 14 23, 0x03017d5d0225cade09d03e45849111dfea8a7e0cea06e2d564ce06a2582b0ae3),
  (3912, .vertical 14 ⟨1,48,1,24⟩, 0xd68e644908dbf6686b41c5aaa717d484d31ac65ef63581ccbe40effcb2e4cbbc),
  (3913, .vertical 14 ⟨1,55,1,49⟩, 0xa8dfdf2ace58c1e6ef6fa8b1e617c1ee6487abbf607a1211a90e95861bc3c271),
  (3914, .vertical 14 ⟨1,392,1,56⟩, 0xaf6c5e84924bbc3349674d97aed79a4a59ec4076da6acf7eca5531d7468ecca5),
  (3915, .vertical 14 ⟨0,1,1,393⟩, 0x93e7e06b2a7a8d699608f3ae29038d3131bbcb98437cea07e0588174315643d4)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 14 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y14
