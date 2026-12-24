import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX21

/-! The queue entries from slot 48 on of the low region at the rank 21, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X21
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 21 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3443, .horizontal 21 ⟨49,1536,21,512⟩, 0x949fbe9b3cf2122985c1a7255f9000a0fb5b036d36b1553bc75454b9badb10f3),
  (3464, .horizontal 21 ⟨1,35,1,33⟩, 0x1ef9503b421ddba1e24752b7e8d9ab8306c689de468fe3c1068a8ec3ce5191a0),
  (3478, .horizontal 21 ⟨49,2112,59,2112⟩, 0x9f63387584b75f48cf756fb6087ca8c53e131ad852c89d14abb060c6091f03fd),
  (3492, .horizontal 21 ⟨1,48,1,44⟩, 0x7094d2b191558fac9f46f9388acb00bc56f5cdef5ba590c70413434b3f0f8c51),
  (3511, .horizontal 21 ⟨1,54,1,49⟩, 0x965b614f780df300e7eead32e8879b512586bb7546c15c85472bde6c3ce0a643),
  (3527, .horizontal 21 ⟨19,1568,29,1568⟩, 0xd65ed8db5700e0730e5cd4ffd3006690e57343c418c38980876ee7a679c04887),
  (3549, .horizontal 21 ⟨1,98,1,83⟩, 0x1d245f94356a33a1f991702e5bc084a423f32d42d67d5b09c22069bf27ffe879),
  (3566, .fixed 24 21, 0x4e10934c21bf7a113a6376f075c21ab596d26792afc78fe1db9214298e277595),
  (3591, .fixed 32 21, 0x8126c3e17d452a97735556a1a7ec717f11aaf2a8dc666ad70d82d3d38b96620d)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 21 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X21
