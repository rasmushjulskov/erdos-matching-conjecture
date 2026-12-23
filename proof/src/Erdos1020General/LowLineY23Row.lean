import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY23

/-! The open queue entries of the low region at the matching parameter 23, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y23
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 23 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (634, .fixed 23 5, 0x6b2c60737d3fbeeefadb7a682fa02e9471166e3e4492336a0110d7354d52d6f4),
  (635, .fixed 23 6, 0x9329ade1389b0526a8bc1fbcfa3e77660eaf0c05b107d739ec89b4d8bdc9df20),
  (636, .fixed 23 7, 0x9b7a47a8f8b0bb3b2dbb631e7e4bc380c4e8f2a6d6ff945e7a7e7d04c90404c0),
  (637, .fixed 23 8, 0x7b81654c953075ffed1233bbd9fc2be2d87cc31d29b45e29e511b74873a3fb65),
  (638, .fixed 23 9, 0x9c560de9f09bb64e67f9915e537c5e638051c152fb27384f312b9b86a023acbf),
  (639, .fixed 23 10, 0xc8dc993ab77fbc6791cbedc65b5d7b186acb75eef07fb78740313a59591b566e),
  (640, .fixed 23 11, 0x10cc9b7532cea36da031098c4544bd3bace7fc6d4f9fab08b50329561fcb3149),
  (641, .fixed 23 12, 0x519c33082b237f2fc8990e8b80905828775c29945e4f928eba1012deed16dd31),
  (642, .fixed 23 13, 0x98820e677788618bb154e9ff8f811943f867e9ec0667a18bbebba207cdc73d1f),
  (643, .fixed 23 14, 0x96d233818320dc295fb4a0f0695efc8b5a75daf7b58f1720734fd6efa1e72952),
  (644, .fixed 23 15, 0x45a01093d605a2e8abf15d87b76b926258931a467294894239dee9c7232066b7),
  (645, .fixed 23 16, 0xcec4be97d7700f17724aa3283c0f647de3e886a5b9eed25f25377f5ef9729c36),
  (646, .fixed 23 17, 0xffa92371f52facd00ac676ed9188692f9384d764aef469af067d910bf5b45463),
  (647, .fixed 23 18, 0x76017ee186a763c74075b3f2e7c0691f030e2677d2c30da69d553ced1514c058),
  (648, .fixed 23 19, 0x7c250ff81dc5d121fba66cc1f69cf035117cc38d4020bd8bf35b34cfb4cf65d1),
  (649, .fixed 23 20, 0xb7feaa71d202502e7212636fd3e84107a0095a52e986bf45a19d52784aa3171c),
  (650, .fixed 23 21, 0x74b41ad70ea1a426e19075817b48f4718f74a4def62910e8d7db35d6ef41256e),
  (651, .fixed 23 22, 0x881f8a67daa266edb2ee5f9faa95b46f6c5372196a625b30cfc00ad9f4a340dd),
  (652, .fixed 23 23, 0x3f6ade5a6d254137db98ff55ac873df22ff75c1966311960b0a2e2735ffb24ce),
  (3948, .vertical 23 ⟨1,48,1,24⟩, 0x8fc5bb0a7f09dc997e2a0b52bc1666999f6990fe76d69791dac0e6e3ac2f5704),
  (3949, .vertical 23 ⟨1,52,1,49⟩, 0xed5f2becccf3df4511bda35f10b5b7f9ce479bd154b12e92fc5ccfa86971e4d1),
  (3950, .vertical 23 ⟨1,784,15,784⟩, 0x4eb183615e6d38ef2f00c9fb7192213f719641ae8a406aaf3b02fe13fc5ceca7),
  (3951, .vertical 23 ⟨0,1,1,785⟩, 0x6738d31e662879adef9e6a9f5e40e47428163bfbf084904a7cd8f52d3d0a0eaf)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 23 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y23
