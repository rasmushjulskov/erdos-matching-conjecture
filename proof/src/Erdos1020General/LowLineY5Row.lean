import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY5

/-! The open queue entries of the low region at the matching parameter 5, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y5
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 5 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (292, .fixed 5 5, 0x4b6aaa0993b7237d452512341dcc51c75e7349009dfa701b61d6ff291b0946c3),
  (293, .fixed 5 6, 0x15245c8e180f2bf23566ce1b32561b376b849bd947f3dfcc72768ad086eb505d),
  (294, .fixed 5 7, 0xc79a690a944a4c9e159c81191bc468b2e42fd277a216bf8d26b6dbd27cf2b166),
  (295, .fixed 5 8, 0x01dd5091119da6d035f0dcf60f89255931e897de5bbc1b2393c3fc9159e335a1),
  (296, .fixed 5 9, 0xeb1210e62215026d68f8583ad22156765de26a03688df82f95e9a7c99376bfa6),
  (297, .fixed 5 10, 0x3cab7f9aa009a7f1b5c9e40af812222bf87b4926a8e26ef02d9feb36995ce403),
  (298, .fixed 5 11, 0x3557e3fb2332e87f9e846f20ae2b40dc8f9a32a354261e8240311b3a7a672bd1),
  (299, .fixed 5 12, 0x7b0804a47e84b732f23d50503a50ef9c90ba13d5e8d74ed95857426c8eba734f),
  (300, .fixed 5 13, 0x0de55422dfb2c13041cb187ffdb57b6e949a358f5a2f94ce405c3d79d207599a),
  (301, .fixed 5 14, 0x48e7abac801ee03edadfd5080f7f2efa51b779850ed966ddb83887c641f52224),
  (302, .fixed 5 15, 0x16a04a5ce3d09f2ef97c0de1f47f060156ed6867a09b0c51a93c2650bb7ff7eb),
  (303, .fixed 5 16, 0x41f6430dc2740b8042d91b4a91146990deefacfafa31a43ebba6fff708b31a7d),
  (304, .fixed 5 17, 0x1ca94ac8c179a36cc515c16601508edcff3dbceaf6d3d3b422a3a795c4cc9f3f),
  (305, .fixed 5 18, 0x347836c9cbb5130d33449a45c428027923727590c9f6fe872704cd0ef58cfa38),
  (306, .fixed 5 19, 0x2869cab364acace6538cab40a64e1c2b2b29799e47b91798ba7a5b43d4a99e61),
  (307, .fixed 5 20, 0x42b23ac8a7b404f1d8e6453a2015e357cfab0e0ae8a380fc87b6339a135039e1),
  (308, .fixed 5 21, 0xd7bc23ee9381503b3e67758f824bb2134dde59fab284fa6d48f96c098c9e7c25),
  (309, .fixed 5 22, 0xf4bc01bff48c8ac571b9f8eb58a63fe77f299e24d1aafabe94e8d1c591b53c7d),
  (310, .fixed 5 23, 0x350cf4d02c16b7c1374beac145b1630d673bc327332b491d5d6e01d149ed2f4b),
  (3879, .vertical 5 ⟨1,48,1,24⟩, 0x6dc957c2e80d21c5c9ce6ccc16d28632d7ab073c86f312114768aed3b5c5bf2c),
  (3880, .vertical 5 ⟨1,98,1,49⟩, 0x6f2739d30f5ebaff5197807abc77664cff36332067bb43855ff0017212523f13),
  (3881, .vertical 5 ⟨0,1,1,99⟩, 0x3251e1c4a1456523eede9d7bbc36a4aeb949caac5f79875b9eb6458f08d1c0d9)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 5 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y5
