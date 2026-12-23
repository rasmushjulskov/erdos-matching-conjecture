import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX10

/-! The queue entries from slot 48 on of the low region at the rank 10, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X10
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 10 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3434, .horizontal 10 ⟨25,768,31,768⟩, 0x17a8307d1738a34962fafc8272923eb9b0870db3b39a8c713a8857e93e4e0531),
  (3453, .horizontal 10 ⟨1,35,1,33⟩, 0x724ec29ab6d753eb28704d9257a276f94fa3922aaae587f293efa251c99ea824),
  (3467, .horizontal 10 ⟨49,2112,59,2112⟩, 0xee56e0951e64b0aeaefa637921028eec83f2448aa23377f0ae4f1c33c83d1111),
  (3481, .horizontal 10 ⟨1,48,1,44⟩, 0xc96b059d7fe6ef993c522585ab7cefacf744c8e6fdcf5ce8ef1aaf43af5af8b3),
  (3500, .horizontal 10 ⟨1,54,1,49⟩, 0x6a115656e33559cc4c03fa6c84b3a2eb6e522f886a052e97be5d132cb0f4ad58),
  (3516, .horizontal 10 ⟨19,1568,29,1568⟩, 0xeaca4fc8b7c933b3d8b7de5f0aeba1fb18706f6e44c5e227cedc233096ac93f4),
  (3538, .horizontal 10 ⟨1,98,1,83⟩, 0x230085a7dc28b6fe817506f051482c784a910f10546da598d51569b4961490d3),
  (3557, .fixed 24 10, 0x838226d97918054c2db869a006ad2d5b964989632044599cb62dff809fb153f5),
  (3576, .fixed 31 10, 0x00dadfff53e141fca86e6118a13893c01f1d39d65143092395b12f93708dafcb),
  (3582, .fixed 32 10, 0x7ff8daa9022d72526ce1ec14fb0a3d3cb835a073d3817e4d973db12b45f12ad5)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 10 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X10
