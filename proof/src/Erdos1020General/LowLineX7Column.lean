import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX7

/-! The queue entries from slot 48 on of the low region at the rank 7, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X7
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 7 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3431, .horizontal 7 ⟨25,768,31,768⟩, 0x5d61f1676057830d6c5bd1676098d3d27ee23d8312c6e4ff53012514a41c392f),
  (3450, .horizontal 7 ⟨1,48,1,33⟩, 0x892247529b5cf47f02a7ec51f913f92cdb69190731666f12ef194fd9497f6310),
  (3497, .horizontal 7 ⟨1,55,1,49⟩, 0xde4bcb459a3f0f4479022f3537e1b8a08768cf1bb594d5d41b1e550f4b8add18),
  (3532, .horizontal 7 ⟨5,392,1,56⟩, 0xfaab9da6815f95690da680c68c2c171254922b54adc289374efc3e0fc5031b9c),
  (3535, .horizontal 7 ⟨1,98,1,79⟩, 0x17d71f762e10c6102fe6bc63321030e696126e71c8ad6d76c36f2e86ab2fa5b6),
  (3554, .fixed 24 7, 0x8d920a1a3a49918b9c05019957471ddc1460f67c432d3ec437bf0d0434a2ccff),
  (3573, .fixed 31 7, 0x196f3c2d76de89b1d8826e69ae1d80e361c6275b545c58bf41fc4b274e8ac925),
  (3579, .fixed 32 7, 0x688f1718cb493122c057de4e53b2abc74504410b375d3a4ad6a925ae9bed7fb2)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 7 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X7
