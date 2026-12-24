import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY18

/-! The open queue entries of the low region at the matching parameter 18, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y18
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 18 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (539, .fixed 18 5, 0x7361164477d2e14e879f8fda5ff2dfb6ba4b5662a25f782a6ab21c9ad738ba28),
  (540, .fixed 18 6, 0x83fbdd08b444f330b8259d9a1b26b1970b2d171eb9845f0dbc0c09f05a8eca6d),
  (541, .fixed 18 7, 0xfebef23193daa9a8b8b64ac19146bfdf6f0aea8401c1475277dcc0ee2a931f37),
  (542, .fixed 18 8, 0x01e3f27813c2194380c4e817373acf7e95284813d6735c6962a403ba1c3d4707),
  (543, .fixed 18 9, 0x0e8fd60d552491a5571bef4801cd0d64d44d4e66bf6377446585ed4bea0cf272),
  (544, .fixed 18 10, 0x7fb5a0c6e9d2c2eb0435ee08ccd97cc8f92724383fd288b6ecf509348ebcd54b),
  (545, .fixed 18 11, 0xae4b7fcf73054d7934169dc9420b4a0157c42949f9b1261c8768b39f84018e1c),
  (546, .fixed 18 12, 0x4741748e509d0f7c697c32820214df31bd6398054e0b7d64f3383e0fdd671942),
  (547, .fixed 18 13, 0x5d6c94f2e472e6a90be03cdc027dd4696c205eb7076b035da61728ffb2a47f68),
  (548, .fixed 18 14, 0xb4948172c31a3d35433b99a0cfafdec903058e23f33a17fc83cad8f8be73947b),
  (549, .fixed 18 15, 0x59904a85384862429bff2c1e90fd8a77cb0f0bb16bf438427e7b5438d64850fe),
  (550, .fixed 18 16, 0xfb3ada203e15ccb9bee1d1328bf9382580031b006654c5f26f2a3af07e4a2c4d),
  (551, .fixed 18 17, 0x5c3246d67e103298084b4b8c7310895e1a9fd2178bc167b28ae2a0828113f077),
  (552, .fixed 18 18, 0x81221bc07e6e91b6ee72cbb59e116eb9d4b8a454c13c28d3a3d64687578f2136),
  (553, .fixed 18 19, 0xee191761f08cce40f2b6da06182937b488c6b85c036473c99375e57e6ebd0443),
  (554, .fixed 18 20, 0x704aad24c50cc03aedbc6ff19a13890edf9a053f43951640eacdb74effd505de),
  (555, .fixed 18 21, 0xaedb4431fce945b3783a7dc527e682fefa8d42c0f05065bec3fa52f2fb393afa),
  (556, .fixed 18 22, 0x4382ea514876745b60e7f171670cae3a5762323c411375e15cad114fa02cf911),
  (557, .fixed 18 23, 0x1f8eee053fa3039d1ebbf08ea6aa84e9147c835a6b1cd14a7811f1a70f3b8685),
  (3928, .vertical 18 ⟨1,48,1,24⟩, 0x107127d899c9ea1cc87e3f8df5f267cc9f98ddfce7d07c949355c89cfbae7ef7),
  (3929, .vertical 18 ⟨1,52,1,49⟩, 0x865553c57ef2310eb9cba0fffe22c55e23cb1e8517b1351966177adf6d9f0538),
  (3930, .vertical 18 ⟨1,784,15,784⟩, 0x9a5eebd4280c1d5c0bb5f0aefb35d9e150cd6d9fe23102aa0d440cdfd76473c2),
  (3931, .vertical 18 ⟨0,1,1,785⟩, 0xbe7a64d9c4c59d8183c3e18df18d78ae842fdb5158be1668861cd16f92c2dfc4)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 18 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y18
