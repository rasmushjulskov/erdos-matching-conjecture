import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY7

/-! The open queue entries of the low region at the matching parameter 7, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y7
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 7 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (330, .fixed 7 5, 0x8ae7afdcd1030e0d51b5dd2bb5fc6717b24fd5d3737c87e4132db3fd2b0eac4d),
  (331, .fixed 7 6, 0xcb696d34f54e728143ca93843625771040eacb2316841e1ebc935785d64f1360),
  (332, .fixed 7 7, 0xd6c0f722e33a3faded4ea2aabac985a3bb28629f631ba9f4ca349038f5029b72),
  (333, .fixed 7 8, 0x9dfe1ba619a6558a7e41fcc61870c0e54cd20dd1067c2fd7057cf07d2639f958),
  (334, .fixed 7 9, 0x1a598664947f05f0e9936b7728cb88ea6b061beb3d285717be895e89919f7f79),
  (335, .fixed 7 10, 0x69a183047b536444d5523037f927acb6b3f8ae7c7e179b1b1b1b38069f44a93e),
  (336, .fixed 7 11, 0x0ae8ad14ed2ee6cf5ad16fdacc31930d8d4a3413622fb0322b77755369e825f4),
  (337, .fixed 7 12, 0x0ea9966be4d81f55df3aa4b63efbd2abc9cd3974079070db2a8cc146d833842e),
  (338, .fixed 7 13, 0xe6cf2f206ba5571a1d7787b20698348777533f1160e6b57cc9c774ff6eaec562),
  (339, .fixed 7 14, 0xe34676677568a88ac3a496cad84697729d1e129296f9ee943f644acb96a72c94),
  (340, .fixed 7 15, 0x02a42bed628ddf905dd0d2970de31ec1e2f4508840c90392226e7f3b68bd371b),
  (341, .fixed 7 16, 0xbd0bae8e0ce35f5ebba9217c7ffa2c337436eb33ed1b1da99dd25106d439f9d3),
  (342, .fixed 7 17, 0xb3542dcdc7d6c0e642773468d59dd530ed7d5dc6df37d60dfca9f58375345f4e),
  (343, .fixed 7 18, 0x8083a0ab743948fcef385a6a609ef6b6684b45b9c699da50d48454d8707603aa),
  (344, .fixed 7 19, 0x878ed9a00064532c57dd0b730f825c8c4850a6987917f693fb11636ec6018497),
  (345, .fixed 7 20, 0xeaada98acf626eadbf58907ca1b80b78906f45b4ea6c61d48bf888e4c19bb799),
  (346, .fixed 7 21, 0xa20196bc54fd03c3e6f74ff37077c4b887ce5c659b758ab7946ec1aaec3de93e),
  (347, .fixed 7 22, 0x8b4c56a32b00e419e061c0325653404cbb55e34f1fb46e6f9255eb86afcedb3d),
  (348, .fixed 7 23, 0xec2ec297aba067b04e45874aa6ad0478e4f097437bb31c6e6ed1e17a212a903e),
  (3887, .vertical 7 ⟨1,48,1,24⟩, 0xae951c85d80406c04bcef84fff195d775b4b7b7ac749cd6f55bc75bb3a5e6189),
  (3888, .vertical 7 ⟨1,98,1,49⟩, 0xbb1b5dd7206b02b0edec2c1c12d02a221fa123ee7da53da0eb531416a7c9d25f),
  (3889, .vertical 7 ⟨0,1,1,99⟩, 0xae81eb327693631b22842985c8c08f26466de357fc19b277093665950ffa8c75)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 7 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y7
