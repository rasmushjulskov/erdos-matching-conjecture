import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX22

/-! The queue entries from slot 48 on of the low region at the rank 22, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X22
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 22 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3444, .horizontal 22 ⟨49,1536,21,512⟩, 0xbb4c2ea3bdb16d45bd4662f2b9e1434994744387b50451ee5eb3951639abb788),
  (3465, .horizontal 22 ⟨1,35,1,33⟩, 0x926a6621282046e4b0f2ff0cbe6070c9cedbb864b4de32dc232d51c02cca0a03),
  (3479, .horizontal 22 ⟨49,2112,59,2112⟩, 0x6ee72b8b9eea4fefa2d104d4a5b2fd0f5cfbe52682932c6d20970a978d9ff52c),
  (3493, .horizontal 22 ⟨1,48,1,44⟩, 0xabdab7946ff8f63f59e325d321fad5557db8780fa2e4f047b462c81c123f781b),
  (3512, .horizontal 22 ⟨1,54,1,49⟩, 0x29ed0ec2facefa8bf4be9b19e79dfe9dcf04fa5022254db7c55b6c4864ce1266),
  (3528, .horizontal 22 ⟨19,1568,29,1568⟩, 0x763696da4c62a153bc71ceaa8cb1f1a0270f7cba991a364a104fc12e7782f276),
  (3550, .horizontal 22 ⟨1,98,1,83⟩, 0x9d0baa977b82c28dcf6ff44a8210535001371ec347c9a55d1409a7d71d8e3ee1),
  (3567, .fixed 24 22, 0xc65009b2c1cda826433fd048d80597ca6d0315c899bdf90cc2c99f1ed5562352),
  (3592, .fixed 32 22, 0x5be80ef1291c55a1b388c9743a565eb9578f580d8e0a984eb54d2261e2194f57)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 22 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X22
