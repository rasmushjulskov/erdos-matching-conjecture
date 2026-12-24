import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX12

/-! The queue entries from slot 48 on of the low region at the rank 12, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X12
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 12 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3436, .horizontal 12 ⟨49,1536,21,512⟩, 0x323580ec334bcfb4462dd0361dcc42a1c44bc5d1422036d8a23d2aa1e24f395c),
  (3455, .horizontal 12 ⟨1,35,1,33⟩, 0x73d0059d75cd61ddaf6564762436bb23862f21e9d74b1b49f65790f749ce97b2),
  (3469, .horizontal 12 ⟨49,2112,59,2112⟩, 0xebd48d5c8ebd7ccb5675265c54e3e5337813a14b39625d7be26ba0f87be7c26a),
  (3483, .horizontal 12 ⟨1,48,1,44⟩, 0x5820e49c3b4719c6e862f3a7af184bf41af5bfc5b95ca995c0f854168e4cb893),
  (3502, .horizontal 12 ⟨1,54,1,49⟩, 0xf775df783c159717d2ed80bbe86bfb095b7e16732804b0e7f5d9185b9e048e37),
  (3518, .horizontal 12 ⟨19,1568,29,1568⟩, 0xcd438bd5c1541dd3c7434ef8f42ceeffff7bba34897b17ab7d1bb90ecb5f2a21),
  (3540, .horizontal 12 ⟨1,98,1,83⟩, 0x5fe8ef3908408c39a070f4f34158f82712b99078556108cae8b5860e13438d20),
  (3559, .fixed 24 12, 0x785e30a3d473bb07c403b8a1fde7c8d01c0f0f621102448939bacc87ecbd968b),
  (3584, .fixed 32 12, 0xdbb62bce82d73a4bf8f5f969fd1b93ec3dc4c572a02a25123e575911cbdc721d)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 12 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X12
