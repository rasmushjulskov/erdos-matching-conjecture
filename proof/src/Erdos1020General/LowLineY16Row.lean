import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY16

/-! The open queue entries of the low region at the matching parameter 16, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y16
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 16 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (501, .fixed 16 5, 0xf55d8da1af1a6d53ce19c5ceb40fe6877b874466fff833d63fc8b2c1e0028de7),
  (502, .fixed 16 6, 0x229d0459d619b9383b36eb62064ac6361770beaafdf7d85cfe08ff16d4af2c1c),
  (503, .fixed 16 7, 0xb6a3ae6a0f63e8c6266eda9ee4f70eb7a1c70a386357d657693df4ae859be638),
  (504, .fixed 16 8, 0x9f8888bfb13123c0ed8d59717c8467394916ba9e05be03cbee88a3ee6eb1e7dd),
  (505, .fixed 16 9, 0xe70881852f243525658385e2eaf9f1f6416e9185645139057d6e1779a5c8a277),
  (506, .fixed 16 10, 0xaec35e797c0ebd07b0f4eeb2b80a5d837418ae0fcc8bfb514945e3b0bfe41b80),
  (507, .fixed 16 11, 0xbf747f91227d6ef02df6794959e3b09af0ee2a04fcfb1eda1b3087344501e091),
  (508, .fixed 16 12, 0xbd5069f950c21839c63573c2074ec4ae3ad54aa254c4c9d71d9ef978f0137fda),
  (509, .fixed 16 13, 0x7d75e976c0bff16b96921f00abb623c28c9d9e8e8b1aea4e63dd2ecd71cb2f47),
  (510, .fixed 16 14, 0xdfc91e60c5405593fcb46038b90654e00e32b3f286cd8f390aa507242793e621),
  (511, .fixed 16 15, 0x31e6f9047c2bd19e2541b65beacadbd5e8db12ab5be66549d7a34b6460ccfa30),
  (512, .fixed 16 16, 0x133b54eeed8e8d901f358634c139030bbc9d288f27d81a6c9ea73a350fe7e402),
  (513, .fixed 16 17, 0xa1ef3e2805472e293e1536b82fb2078ab1ce2d9e50e10f0cc0f3a2ee002bca40),
  (514, .fixed 16 18, 0x618d287607a0f20a6007740c14d47adad2876c7d79af7b88a0331b96de6a73c7),
  (515, .fixed 16 19, 0x591b30d5f4a56ff35bee72a4810488c0d00b723f94902df797819cf433a7e9dd),
  (516, .fixed 16 20, 0x835154f88f8300e578e2705b54f08d10b766537d2b143acd1a91fac02eaa908d),
  (517, .fixed 16 21, 0x5d3fd9a9281c0ebf466d661529659c4e6ecacb1c1cf7a8ac6ae6195654d20571),
  (518, .fixed 16 22, 0x27ee4a8d0a637ac12e1710ade5963840f69707f735eb833120504cfe11364ec1),
  (519, .fixed 16 23, 0xe7de700e48eec3e18a8218aa98f23275c4609c22052cee5a02fca367e79777c2),
  (3920, .vertical 16 ⟨1,48,1,24⟩, 0x208c74248dd1c90667c200588bf39f84724286b69ff92990f762e53a0f475ebe),
  (3921, .vertical 16 ⟨1,55,1,49⟩, 0x5b88cb185a0f151c135f1780713366ca2a883f8d4b6e1bb693c59bb11823024b),
  (3922, .vertical 16 ⟨1,392,1,56⟩, 0xc2d464286a7fd5beb600b5198b81cf6d461cabeb948b6255d5508fce9cc8b20a),
  (3923, .vertical 16 ⟨0,1,1,393⟩, 0x4bf408c81109996391d58065bd979ea0b9cfd9a0894d43fdc4a9fcdb240a9aae)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 16 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y16
