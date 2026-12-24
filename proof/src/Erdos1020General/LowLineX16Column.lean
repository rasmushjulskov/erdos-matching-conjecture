import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX16

/-! The queue entries from slot 48 on of the low region at the rank 16, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X16
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 16 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3440, .horizontal 16 ⟨49,1536,21,512⟩, 0x3d076cc7bf900fc1ec532fcd3524c5cc92981ae4e8bd2811ab3b69c2c1f9cab8),
  (3459, .horizontal 16 ⟨1,35,1,33⟩, 0x65e3a15cee8c1c1a8a8899fe75215a610b8ba51cb44f0f4acc40972f0608a5f3),
  (3473, .horizontal 16 ⟨49,2112,59,2112⟩, 0x217c670e038d70a3b6819975e8b3cfc64c06fa088a3d52938f411672b8e03cc1),
  (3487, .horizontal 16 ⟨1,48,1,44⟩, 0x6a0c82c168614004f2e2cd181155cd60b80461f5a7f1acc9d46f56948834d953),
  (3506, .horizontal 16 ⟨1,54,1,49⟩, 0x9be7b2ddfb1ea25e5357897c4d57ed3dbe822695c447c2d808b1e800e3c099b3),
  (3522, .horizontal 16 ⟨19,1568,29,1568⟩, 0xe1d7af4be5a9818bc29d2665a3b0d3b68d89de71152e2d809842067237086da8),
  (3544, .horizontal 16 ⟨1,98,1,83⟩, 0x820f3494a5b6f2bcc29d13837301cbf393fe9f4dfc3de6a3bcfb4317d0ebe0b6),
  (3563, .fixed 24 16, 0x19b1500c748aa79a58ca3a3149d12ab5f6c21791eea2a8024402849b614c0f41),
  (3588, .fixed 32 16, 0x1730c969412341c7e86ff20a303f18ebd267e743de3a0085a947976ccdebb530)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 16 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X16
