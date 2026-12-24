import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY17

/-! The open queue entries of the low region at the matching parameter 17, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y17
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 17 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (520, .fixed 17 5, 0x7569d3b40f112b6061f04a5d62bd4852268e7d052de92a075913c880e47bb3f2),
  (521, .fixed 17 6, 0xbe64b4514dcbd43e8e8ae6317c285eb89de89b831d47c9592b9fc201562f4feb),
  (522, .fixed 17 7, 0x354d141a8d767982458116bebc8673ebc8eaffc07a3fd39f892e75e22ac2b2fd),
  (523, .fixed 17 8, 0xaab94a99362fe89d55ba487205cf005ba6240ed9b8890c65da7c87b1575e386d),
  (524, .fixed 17 9, 0x3f5b67a7b3f9c36c66dbd5442438e50fc2e2ba02ec68c5a0541975e3b6bb58f2),
  (525, .fixed 17 10, 0x33f391df96bdb64221bb3e96c991845faceb5d1c44322b5c6a7bdd506d3577e5),
  (526, .fixed 17 11, 0x953dafa573be0b09eb649dc5c73703c0fddc244624862e73c5ec4ade7101d5a8),
  (527, .fixed 17 12, 0x70e69832932d3bc8b32b7208a82e02a5b4e11048f4f933c546b0ebbdd3f3619f),
  (528, .fixed 17 13, 0x2bcb3da0fcc77126e7f8a584391a0b4692383f4d4e46591f62095b36aa9fffa5),
  (529, .fixed 17 14, 0xa1440fce6a3fd14eac1f108abe1f8ee57c040159f75024c1c83941c60bb5e85a),
  (530, .fixed 17 15, 0x427b54487d77a750c2733b9ceff173e5635436c1d66300b0b4abe2b63e760727),
  (531, .fixed 17 16, 0x04a25e2270857300893bc67f432d6f161584410ce190e8e423dda38bbff90e13),
  (532, .fixed 17 17, 0x68fba054cc41ed2936df19fdb80f03ee1ebe1e0a6c17fd9a90ef70e1fc51cd45),
  (533, .fixed 17 18, 0xf75187cbe706e8c3b6e0827936f85371bd88314c2f2a78f64a2569f2cb3a136c),
  (534, .fixed 17 19, 0xfa614ac1406531195d4ee44c06e6838cbf91e77086868fca8517b58081a1daef),
  (535, .fixed 17 20, 0xf638a577a102bce439b8eb9b5a8f12a30fb27fee06a5df2abd1680973c485fb4),
  (536, .fixed 17 21, 0xa2e9db1d659e4732a6064585e7f7744d7e276746ac106b00b9510a2f108ffdb8),
  (537, .fixed 17 22, 0x9b3cb72046b02f55164e099f5d3c998d0dc68773895c9b3982fb181b478f1bc1),
  (538, .fixed 17 23, 0x06d469be2528884c5f2f5ca37953a9e53219adb73668b1e7967811d34d54e35b),
  (3924, .vertical 17 ⟨1,48,1,24⟩, 0x7acaa0f7dadd74995544830eb8cbda452f292ebef80e3e837e66bbf5b451e378),
  (3925, .vertical 17 ⟨1,52,1,49⟩, 0x3791f904fbbc7a4627c13ebcfda7b67e05524206d34182df5eb0931fc9e6d88a),
  (3926, .vertical 17 ⟨1,784,15,784⟩, 0x447bf79594d8a5d4c0dc36cee8c5e372de32af6fe32913677b778d5c010e2fc3),
  (3927, .vertical 17 ⟨0,1,1,785⟩, 0x0354e84f4d6449d97022092008ed25bc6c50c0ade18e3acf61172d50bf568ade)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 17 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y17
