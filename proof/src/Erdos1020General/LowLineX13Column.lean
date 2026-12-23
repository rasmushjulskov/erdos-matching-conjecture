import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX13

/-! The queue entries from slot 48 on of the low region at the rank 13, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X13
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 13 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3437, .horizontal 13 ⟨49,1536,21,512⟩, 0x1714cfd9379a2eb084190c38c4a660f84575343f2d48aa38a1f04a1627afd46c),
  (3456, .horizontal 13 ⟨1,35,1,33⟩, 0x6c0192e80160d6004d57fdbb4855e6965fa56402b1cd7436bb6f6548df8660ff),
  (3470, .horizontal 13 ⟨49,2112,59,2112⟩, 0xbffc0790327da7bd993f59e7fb206bdcf47696a7d3988ad878269fcd03774629),
  (3484, .horizontal 13 ⟨1,48,1,44⟩, 0xb4a2e123e5fac6f98dc19a94c7682c38409d61cfefe5a47f850253c8f505c0a6),
  (3503, .horizontal 13 ⟨1,54,1,49⟩, 0x4827bc0166f182d4487766260c9c084b064c0889ae317a46fc42f5043cfa4df0),
  (3519, .horizontal 13 ⟨19,1568,29,1568⟩, 0x49799004e647275595fc150ad5241bbad0b71b22a6b6865f00043f6fab75ac3b),
  (3541, .horizontal 13 ⟨1,98,1,83⟩, 0xedfa12eacb906ae44da9edf5dc24b5c85e6978794961ab471ca29c093cf46b4a),
  (3560, .fixed 24 13, 0xd9f1f2ba4c0fc248e2c293162b99d8d3e88064d924938ca047ad636747d391cc),
  (3585, .fixed 32 13, 0xd3a37d2b917b89126a55c4ef256ab130b86546d29ab65395bc3c8f51e19358aa)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 13 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X13
