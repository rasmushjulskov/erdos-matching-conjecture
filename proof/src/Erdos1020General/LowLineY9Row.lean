import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY9

/-! The open queue entries of the low region at the matching parameter 9, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y9
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 9 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (368, .fixed 9 5, 0xdcf793cedafddd39bd6608071c80560a60697632d444378b5e88e5268571cc64),
  (369, .fixed 9 6, 0x3444ac5060b1b812345881be1a4616a49d9ba4411091309d6347b2b6d7160300),
  (370, .fixed 9 7, 0x09c8292f5c5ac5ae34ece77083cf3283b833e01c27cbe0a636d6a1756806eb6c),
  (371, .fixed 9 8, 0x02258e593be9e126fe8df68faf84e25cbbb6fe68d4f855fb2e279058f0a773b3),
  (372, .fixed 9 9, 0x27b6092d10c7faaef628ee8b7271d7254a26375f0d1f6eb2b26d2294b77edde9),
  (373, .fixed 9 10, 0x1a28b30c787924d05f812aaf4b3d3ae4cb4804f39e0ce0c70a89a28e5e62909b),
  (374, .fixed 9 11, 0x5bf87a9deb4e8d6355c591a58ce5fd5f7392369b2de02e8c17436de8bb66c2d0),
  (375, .fixed 9 12, 0x8ea8759e718e357b090e762f2f2bfa33b89b88d362d4fe510e22d7bfa4cb567a),
  (376, .fixed 9 13, 0x9d3bb90e642895b160ed61824622a7d4ac96df5cc56e5210303933064253d6bb),
  (377, .fixed 9 14, 0xe19df778f8db07eb884863bf9882c8bf29582484c4461a77d2b13c08e0bc2e49),
  (378, .fixed 9 15, 0x5159fc3fa59ddf872f1c0d8f114c2e72958bb47f107e52a27b4ae3ec5a99fc14),
  (379, .fixed 9 16, 0x119323fd9e65c31034ee2e92e7e7fff91d30cd2b26020a033b408b34c2af75ef),
  (380, .fixed 9 17, 0xddab5ddde30b9ef92d6ae35499da62f7ab80bf3f2e296c46bd43798ba30c4593),
  (381, .fixed 9 18, 0x4006333aa8dcb18a0b726c2c46eef6c9d59e4702a92fffc070ca6afa25acbe0e),
  (382, .fixed 9 19, 0xb15b132728ff95e8a28372826e4f1014a967bae12b775cb49f37add61e6100f8),
  (383, .fixed 9 20, 0xdd86184a4f728e4be5ab1fef3d2f04ca4da54fb0d55515021f85372d8889517f),
  (384, .fixed 9 21, 0xf3158bf337037e542d6e9c270a75eecba386aba026c073368faa02483f3d0a1b),
  (385, .fixed 9 22, 0xbc2cdc0be58c816c96cf0a7dc01efae4ad7e5dfdef52af6f441f6e29f939919b),
  (386, .fixed 9 23, 0xad45cf7287f529360d0eb9dd861caf23d90f73765af8b6ada30f12035fcdd118),
  (3893, .vertical 9 ⟨1,48,1,24⟩, 0xba25487b65bb19576c4a187ff032971fe0ef0c620d1f7d701ec61ffc0687b681),
  (3894, .vertical 9 ⟨1,98,1,49⟩, 0xf3f11698c7de29d1e120939694df5a38f2e46b165ac5ef520de4e0b5fdd15fb7),
  (3895, .vertical 9 ⟨0,1,1,99⟩, 0xab0949adf7727b728e3a4798e11d047b62a4ff30cb68f0b11f18abbdff2ff152)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 9 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y9
