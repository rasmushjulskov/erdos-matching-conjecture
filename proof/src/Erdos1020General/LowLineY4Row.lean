import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY4

/-! The open queue entries of the low region at the matching parameter 4, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y4
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 4 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (280, .fixed 4 12, 0xe101610089ba556f9ef8c909d112ff1e707248185764761e096ecfadf3b36977),
  (281, .fixed 4 13, 0x49f397009ec38fe18b33f755af373de8a80bbac0f115af6045ff92f09f45f128),
  (282, .fixed 4 14, 0xc79996ec6c951d6e0bfc375586e9d7f3371500168dc2b68c285b2aa81c5fd53a),
  (283, .fixed 4 15, 0x4b5475f39304a96f3b5f42dff71c8326137c5d4762b82ba860c6e7239b28c262),
  (284, .fixed 4 16, 0x551d345e54de4771689ce59daeb22e0822d328a29c6788d287e08ca9d7e2c3f2),
  (285, .fixed 4 17, 0x056750a23778cb1d0f2c9c586469245557b28edb7b1dcb1c2a5241cd2049ed97),
  (286, .fixed 4 18, 0x689a24960994aefb9f8ca9314422c74bd831ada0b3e1ef973e2d82f2c3eac3d6),
  (287, .fixed 4 19, 0x1cb588a5015bf602a445d22339094ac6f9377ddbcd4381ac30376026997d5751),
  (288, .fixed 4 20, 0x6539f416ba4a107105907d6ec15e2079bab013852646868463e8200474ff03ff),
  (289, .fixed 4 21, 0x8069285d5bf56425abba8bb11362d5e6b4fb5a6a415f656821f777a715731950),
  (290, .fixed 4 22, 0x54e31df493e4992be0701e294c9bc49fc81acaa16a9b8525aef5d91b3578fe4f),
  (291, .fixed 4 23, 0x0bd56365b8e2e2e8f66630474cd84e08bb5c02fe9377b7f6d47d090c7d392631),
  (3876, .vertical 4 ⟨1,48,1,24⟩, 0x7344a66cd6c4e5745187fa4d06a2992725193d2ab4ed632f5a31d86032ec4027),
  (3877, .vertical 4 ⟨1,60,1,49⟩, 0xbf5c8033f9d4da7cb1635660216944c8839b4f2fce04e1d6fd7cb275ab3842b0),
  (3878, .vertical 4 ⟨3,784,13,784⟩, 0x5dcbe92059cf477f28b241d5b864359f83f8db62e0a962e9a73a54a205f7e3bb)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 4 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y4
