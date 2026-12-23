import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY22

/-! The open queue entries of the low region at the matching parameter 22, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y22
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 22 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (615, .fixed 22 5, 0x34ee2b5e40c0ee2d6d2701e5875dfd290821fcca168995b3b9e91d84a073082d),
  (616, .fixed 22 6, 0x03f19a5ff99ded3ad271f58190fb7790f750bddc923cadcdbba24753c2ea626e),
  (617, .fixed 22 7, 0xb8de86f98d83753da14a5686887527f5758eaf48323b2fcbe5b36dc0cbd1fa58),
  (618, .fixed 22 8, 0xfec610a5a91f024bf34e8b922017b6f71d5625a735763c98bb95211a3de92b94),
  (619, .fixed 22 9, 0x24af8b3fc6bee8faf7b6f60dbee78811bc98f824e6aa7dc2a5593e30080789bd),
  (620, .fixed 22 10, 0x4094d90fd2b747719e8bf79d3057cd80b21d1ca3d30abb0ec695079d84e694fc),
  (621, .fixed 22 11, 0x76809b9f00d0e6b83c8b189f4ba684ae95171adbedb8da550290a9149c30f69e),
  (622, .fixed 22 12, 0x19dcf12a2bafbf498b31d5e098d6650820403341655685d19d0a448530bcef98),
  (623, .fixed 22 13, 0x7479b372a41c8dab08768879b417b60883c5d7de686fa7e58610ba1142247f18),
  (624, .fixed 22 14, 0xee84a64ecf80f21d30643c394ef1e8e97a1b58db2146c579f2588298c147a42a),
  (625, .fixed 22 15, 0xb51bc4e74cc4977d5766139f7e5dd908d9506213d54d49e0b47959db249ef392),
  (626, .fixed 22 16, 0x1161d6fe8a30c561e503233eee8084c9ec0425bb45af0271a1cdeb4400484554),
  (627, .fixed 22 17, 0xe61c4f9da1330c5604de1a0a011cefb648da9a974d4c97781380e13baae5e879),
  (628, .fixed 22 18, 0xb53baeff5873e7034d95e8e8f6e166d01429cd2ed07b4fd2d5c95c90aca59be4),
  (629, .fixed 22 19, 0x0bafda3c11973b2861a667a4986d525bc810b410e4ee2e1cd78d424ddde7dc28),
  (630, .fixed 22 20, 0x0d6ee7ce54733eedca74e67b1dfb943cf0969eb7671205e8792ce4ead8f6db01),
  (631, .fixed 22 21, 0x5cba9d370ca684830980c00bf3c35c7722f0c4f4d29f9a2a1216265f904c1758),
  (632, .fixed 22 22, 0xf7b1f205a3724435b7f42c31d73f19feb0e39b44a10d9d4578aa0db41651e3bc),
  (633, .fixed 22 23, 0x91a96b84cfff3403e860cc96a9b26636990a9b33ef3c56e7d84bd7041d5376ca),
  (3944, .vertical 22 ⟨1,48,1,24⟩, 0xfdf1d7143c8d2dbda2dd0de00c56213f2934eddb3a1d888c46a2f2305ceafdd4),
  (3945, .vertical 22 ⟨1,52,1,49⟩, 0x525fed2d836ee70e67a4db89db5c954d953172cdcf8f9a9acd7d798c99440418),
  (3946, .vertical 22 ⟨1,784,15,784⟩, 0x655d17d3c3bacaf4cdcf827bf682f8cec152bde82e3e545bf669a4b57274219c),
  (3947, .vertical 22 ⟨0,1,1,785⟩, 0xd087749c0d479b6e115298fef7b5b8580509348282b72b2d1148dcb1be207d8d)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 22 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y22
