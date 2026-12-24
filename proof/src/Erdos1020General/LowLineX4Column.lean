import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX4

/-! The queue entries from slot 48 on of the low region at the rank 4, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X4
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 4 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (49, .fixed 25 4, 0x48d8eacc1bcf53c7f7c202c41d4fa21001944284e44998ee57dc26d1680d5e31),
  (224, .horizontal 4 ⟨13,384,5,128⟩, 0x5eea40162a77066f1815e1b9fd8e223cc95ca70148e94bfa1502597cad16968e),
  (226, .horizontal 4 ⟨1,32,1,30⟩, 0xca92455c56a76573cf5caf026a7765d21016ab791065fa3d0db0798272d073d7),
  (228, .horizontal 4 ⟨1,48,1,33⟩, 0x577d1bf24b7cdce9fe15db26580621c55816e296b1bb7e4ae4d6bb56d733787b),
  (230, .horizontal 4 ⟨1,51,1,49⟩, 0xb1cc5d62115f0995d2fa4740c7f99479bde15932539fb7eab183e8437a607570),
  (231, .horizontal 4 ⟨4,245,62,3185⟩, 0x59bf05201d92223e38129d8de6348c14af71bb621570801d020a28c8c10c8972),
  (232, .horizontal 4 ⟨1,65,1,62⟩, 0x4a2eb3005a57e0703ff3cfdb5831e4dfc78d3ee0c3b6068cae9d10c11b3a82f6),
  (234, .horizontal 4 ⟨1,98,1,66⟩, 0xbc65b3499e39b43b97b7aca7450427a5a09af8530edee62fecf4b8f1c69ef598)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 4 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X4
