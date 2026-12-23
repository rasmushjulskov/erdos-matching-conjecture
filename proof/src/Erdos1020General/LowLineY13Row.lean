import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY13

/-! The open queue entries of the low region at the matching parameter 13, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y13
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 13 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (444, .fixed 13 5, 0x5f88f2f3474124268a6370f140f405e1205eb3cc1dc5734f86fabf8dd6d0f522),
  (445, .fixed 13 6, 0xbb7b39b6a7a61c34e005e6d18e44e4a9777d7f4b39a019b3d511b81eec9f4ddd),
  (446, .fixed 13 7, 0xf186bbd89ce4ba8808f4703dd8d74a1858b7956ae40df225a397fa2ea4763b24),
  (447, .fixed 13 8, 0xecb841700a33dc6dd520ffe5dae63c98a12b1da0104207d36e4ffa5dafef2834),
  (448, .fixed 13 9, 0xfa19da7b55e5db39e84207dcf0da69127d58dfa7868610178eca12f94d616317),
  (449, .fixed 13 10, 0x44cb2145e7ce747f9259e32808bb627d500e58b2fc4acd2a82752816f808685d),
  (450, .fixed 13 11, 0x597d86536b2fb6397e81a2d5bb641f3be5ad6bce88eda82b595f25ca5f3842e7),
  (451, .fixed 13 12, 0x8a4c1e71f6c881ddbf7b2d0638daf88c92a1a161c9650d71431518344bfa9eed),
  (452, .fixed 13 13, 0xe78961be8e6cd545f8eb502540c249182f4bdb070b4b625fa7c798e725fc8752),
  (453, .fixed 13 14, 0x72c392670397215fd3b5cba9205d457f57db73d90b1f0c22f6a55ac77436e584),
  (454, .fixed 13 15, 0xb0e4956dcc891c52a9a4528929b457b82e2946522b3bf2a4951166adc0c4302d),
  (455, .fixed 13 16, 0x6367470f79962bd9c39cec70b6d4de2bf7ca1df27e6f46f44013cb9c8d6ee420),
  (456, .fixed 13 17, 0x25016f74a06603028e10270a4ed6e1a38516781a9547409648baea34907afbcc),
  (457, .fixed 13 18, 0xf22e729d0ce22cdc131e56ccfe74486bd4ad267f5a13567c8603519d9b18f1c7),
  (458, .fixed 13 19, 0x83cdec9a15c0b62a7e4b1a19e03df60002e97e7fa7a6b5a1013e4464aa3b8e0b),
  (459, .fixed 13 20, 0xdc107b1715781dcadd7997b942b9447db9f20dfb1035461d2091ad42e4e774b0),
  (460, .fixed 13 21, 0x7350c802b9f0e0619264aadc9a5621d84c7247f9b06d0a4686033c09cbb5aefa),
  (461, .fixed 13 22, 0xc40c6bb047497929b552d4c2b3520b84f45fba7f472f3dda6f1bce1e284af328),
  (462, .fixed 13 23, 0x288fafb56ec817f3232938b9d7bb02b9ec25fc8a0f77ab5c3b8d5b8ca3270630),
  (3908, .vertical 13 ⟨1,48,1,24⟩, 0x605c1c45c91b759c14d2eb3a80a3ce6f10a4ab3b691b969e495715b7b7b420be),
  (3909, .vertical 13 ⟨1,55,1,49⟩, 0xc4a7ac96d53ba34e6b48e8798fa73e7c562da067d9f9141be3a76c1fddd33c92),
  (3910, .vertical 13 ⟨1,392,1,56⟩, 0x3d88767cade3e300b469c0de095f52bf53ed899978c9ea2e5f800b1e46da24c7),
  (3911, .vertical 13 ⟨0,1,1,393⟩, 0x0cf0577b376f16b75858cfb1ee051b2da4a7ca5ac7cf6523414e025d1ab4e206)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 13 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y13
