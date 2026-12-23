import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY12

/-! The open queue entries of the low region at the matching parameter 12, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y12
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 12 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (425, .fixed 12 5, 0xe3c53bb8e32eb06c01ef5bd163917e80563748f43c076f8015e634fb3bf1bdc9),
  (426, .fixed 12 6, 0xbc9e21e67656448057ea21bf563adde14e9361719e8b0ecbdcb6ad7eedc165fd),
  (427, .fixed 12 7, 0x39306d6e9186bbb87cc1b06a616c09c306ef7dea04cf01ccde19ff6d9001a17b),
  (428, .fixed 12 8, 0x73a32332fbaaea574f1fb9551179fc9fea71a27b718ad96197e4ec2a361aa8bb),
  (429, .fixed 12 9, 0x730d7c2adbdb6210344692a576e032bf5c7e35b5bbfd366d71a9b409314db530),
  (430, .fixed 12 10, 0x631a0deed4b4fc206f1477e245b55537b5a3ead27a1a120e8a85baed440fd311),
  (431, .fixed 12 11, 0x66a9fc247ef7ded926505e807bdddab9bbdea6fad5237d674c4288f60f25de8d),
  (432, .fixed 12 12, 0x6d0e81b226a0561982afa3ebcf6b690eaad03273beda97f1bedd99d49aa00fa0),
  (433, .fixed 12 13, 0xda8e39d8c1fd26437d084e0d31b7bd9705021b5222103970631b834355c077d8),
  (434, .fixed 12 14, 0x52084acf088e5bf6217374848d9f70e5463ecd87c9e9af46854b51f311d55aca),
  (435, .fixed 12 15, 0xac50a109f72ed4534d4641b57e0620bf234a203c41a4d773f331dbfc5bdad399),
  (436, .fixed 12 16, 0x466a1b8cc5bcaa0e30b159e4a86d91b3d48dcc8b43dbcd4b358348a5cc21e940),
  (437, .fixed 12 17, 0x2810a2f4a3804944b09eeb71b0fab74a8a5c7871e9c9fdc66cc564564cc65e77),
  (438, .fixed 12 18, 0xeb642098b413199709bc673618a5f2ba56a5e35aa79dc058397e204ec365254d),
  (439, .fixed 12 19, 0x03253621c57b9f3b1aaeb95371cf796b78268ec770f30d2e499e38cf2a42fa8f),
  (440, .fixed 12 20, 0x9e163b9e4079cdd6a023447d8d8d343da87e784cadecc6cb45f94072171e29b4),
  (441, .fixed 12 21, 0x1a3e48da5ffc6018e39b6bcb07af0c77398a17797ea563b353176c9843d6ae7a),
  (442, .fixed 12 22, 0xa9088cf66f1ad017d8d227df2c2a111155e57331fa5a471e2157f2eaf901bdab),
  (443, .fixed 12 23, 0xd1cff44beaf03f53cc3cd8f73e822e8b44575c145a2c4b36c2d16485a6961a0f),
  (3904, .vertical 12 ⟨1,48,1,24⟩, 0xcf24122371a3f246bc22ac7ce7443cc9869a4584b8aa9b2f27f079921087f491),
  (3905, .vertical 12 ⟨1,55,1,49⟩, 0x7e9d151c61897d441b2fa960e6c520f6a62c4069b6a95f15a8e8e009e13c97a3),
  (3906, .vertical 12 ⟨1,392,1,56⟩, 0x121e7df3f8ecf9bf8fc1390a2ad8594f201671aa541b0ffbd2040dd1af755491),
  (3907, .vertical 12 ⟨0,1,1,393⟩, 0xe92972b6b4e1ecee4de4163aca1b51aee73c65b44322e4c32a12fbadf99a601a)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 12 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y12
