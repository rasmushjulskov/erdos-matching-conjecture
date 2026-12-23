import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX8

/-! The queue entries from slot 48 on of the low region at the rank 8, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X8
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 8 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3432, .horizontal 8 ⟨25,768,31,768⟩, 0x2c9e43487e585b2a32d406df6ecc904456565e2b0f998f01396a2df7f62f3a38),
  (3451, .horizontal 8 ⟨1,48,1,33⟩, 0x480b1c51f8a8397f54f13910dfa54a8758816e374f71a5b2f3a19ac18c7ad69b),
  (3498, .horizontal 8 ⟨1,54,1,49⟩, 0x2a585460148eff2bd9004b3f1b7edc8996707138efb0f2c5deafd29d838da288),
  (3514, .horizontal 8 ⟨19,1568,29,1568⟩, 0xf2e7f38afa564a9f2e5bc999bcda198e263441ee894e7aaeb42e7c83065ea378),
  (3536, .horizontal 8 ⟨1,98,1,83⟩, 0x0435a10416394876df564201a24799913969f5a79a85d3b4a425fe5ff2fee683),
  (3555, .fixed 24 8, 0xcfa9c73de94fe4b5d87e35f3bd558e862fe25207525fe16eb40bade89d5bc8c6),
  (3574, .fixed 31 8, 0x105a93330b27dcc61b7498c50e4b685cf6e8de98a89d72bf73a99f34dc7ba296),
  (3580, .fixed 32 8, 0x024e937999f017407a081a882f15391ced6c90f9b7859f110f05a4e29716b7ec)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 8 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X8
