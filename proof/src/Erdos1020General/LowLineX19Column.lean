import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX19

/-! The queue entries from slot 48 on of the low region at the rank 19, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X19
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 19 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3429, .horizontal 19 ⟨1,32,1,24⟩, 0xf0ce9870770ec4bb22497f90667d314d03ea39384d887049100f499ef4ac3320),
  (3462, .horizontal 19 ⟨1,35,1,33⟩, 0x051a2a28fba6c41406e063442d1df5c58cd03f6feeff6e193629258e17a78fa1),
  (3476, .horizontal 19 ⟨49,2112,59,2112⟩, 0xf6e584704be6c49cffeaa6bb29596f809fc5c1cc47e66a674a0802ebf5e37bfd),
  (3490, .horizontal 19 ⟨1,48,1,44⟩, 0x5fef4458360455a6c7b41d5850a0a0ab1f4abd750c485ec28ed6c65e536bbf91),
  (3509, .horizontal 19 ⟨1,54,1,49⟩, 0xfc0c03fd01345f8109298052aeb6bd455afa0bfb30f16cbdc64ada43c99d585b),
  (3525, .horizontal 19 ⟨19,1568,29,1568⟩, 0x0920f18b37d5dd7b7304da9b7144ecb7b61c5bc58ad58c90639b148be578b978),
  (3547, .horizontal 19 ⟨1,98,1,83⟩, 0x90dafb6363765cac773d1cec3b8b96d0177569406eaaa651cbae597d471559f8)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 19 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X19
