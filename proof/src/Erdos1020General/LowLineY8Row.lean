import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY8

/-! The open queue entries of the low region at the matching parameter 8, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y8
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 8 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (349, .fixed 8 5, 0x537da977d425f169a0964702318a184c544ee5607f62707607647402ea15142d),
  (350, .fixed 8 6, 0x8e28062a04631a0d002b616a7121237528d3eb5e25ddba079edaf9c02a5bc8bb),
  (351, .fixed 8 7, 0x5da157a82f5f3ec7e3af0eaafe1a80c038a20f7da90deb76bde37700fb78e0be),
  (352, .fixed 8 8, 0x6b4e5206fa90b42110c093e60968b3d444f939179f0cea7eac188c734d32ae4a),
  (353, .fixed 8 9, 0x364a6ea947a39821f6700be9e94ded8340485ec29b1ce67e261e71dbc958ed3f),
  (354, .fixed 8 10, 0x27411f8973df3e40b4a1fdf98eb73b3d49aae26a3ce4938f47530b43f0a724e8),
  (355, .fixed 8 11, 0xacbb262ddc3b9968bcc308d726a6aa7704e8c0fd7055a4a2759bd53db334f985),
  (356, .fixed 8 12, 0x6bfa9892009da708c0795a4dd273fe79e601dfced4ed6a07b3deb0ffb6eea2c7),
  (357, .fixed 8 13, 0xee6c7a98731b904278428eea064af37ee176072b96a4ccd69088c11030717df0),
  (358, .fixed 8 14, 0xb3a9bfe9be657eb0f976cf9b7b220becb318b59e629da2bc85d467d08eb93bf1),
  (359, .fixed 8 15, 0x64ee18ef802ac0cb1a9ddf2821832a317b396f4b0f81e966e7b06b2fa0607a67),
  (360, .fixed 8 16, 0x235e1a667867ecb6363850d64f644d469ce358872b6bd709a050a38a9367514e),
  (361, .fixed 8 17, 0x77f4306a62e3884ce689b7c70b443f0f59bd9800b16d58442f61bdf3a0285792),
  (362, .fixed 8 18, 0xa965fd7fcc311d6beb8e163df4ae406a415f55816cd216ce760850a4834a8a76),
  (363, .fixed 8 19, 0x581afeabc2569e681eeddcaa894868fe465f120524e6ec879371359e0725a346),
  (364, .fixed 8 20, 0x013c62cce06281832adc61fe28893d9ae98454e3004809ae21d42c23cfc177ed),
  (365, .fixed 8 21, 0x80d6745b0303e42063968e9c438ee74b021bc14a155497e54416de827cd02301),
  (366, .fixed 8 22, 0x39d73ae04b886258e12b9a27d22138c4ac835cc1319325f9592a034434ae08cf),
  (367, .fixed 8 23, 0xa3e362c27a93a964fdd983ecb685f9adb52b42f4ee0177dc93fd01b30b7f0dd3),
  (3890, .vertical 8 ⟨1,48,1,24⟩, 0x81d2b1a7b3bb454848da561faefcd43b53cd56ea305ecd2ef435d85fe78b28d2),
  (3891, .vertical 8 ⟨1,98,1,49⟩, 0x13d6318f1f5554271d2cd9213b553029baff7c0aaced51a6f1a950e7efc32e21),
  (3892, .vertical 8 ⟨0,1,1,99⟩, 0xe6c89bee86998fc79797c65b760b107d1f44376d652752d91f26b5fe83d46579)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 8 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y8
