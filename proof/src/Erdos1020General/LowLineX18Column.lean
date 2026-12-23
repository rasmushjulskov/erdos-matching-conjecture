import Erdos1020General.LowLineStrips
import Erdos1020General.LowLineX18

/-! The queue entries from slot 48 on of the low region at the rank 18, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.X18
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Column 18 := ⟨by norm_num,by norm_num,fun _ lo hi => certificate lo hi⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (3442, .horizontal 18 ⟨49,1536,21,512⟩, 0x7d5e0fc8f2d76af165cee4db03e5fd4f9c5aec18325e6854cdf1673a1cb6b465),
  (3461, .horizontal 18 ⟨1,35,1,33⟩, 0x18c366f68c49920f2bb4a53eef8e1ea9dd58e3fbb514564d54aae62a711f56b0),
  (3475, .horizontal 18 ⟨49,2112,59,2112⟩, 0x8b5901985cca05f7cb90ff600f9c9f9cb957fe972ea9fd043918778e567f46cf),
  (3489, .horizontal 18 ⟨1,48,1,44⟩, 0x85a580465f1a629170f64e623bbae29def8dfcf3ce4b7e381c29e605e7c5d149),
  (3508, .horizontal 18 ⟨1,54,1,49⟩, 0xaba71a4bcf67aa83dae04a4503eb1917fe40d1ed54bbeb7a86a2741a31380d77),
  (3524, .horizontal 18 ⟨19,1568,29,1568⟩, 0xc2937431f55a080c78e2e3d1f38361c879810cd895f52ec112450bb081d9a4fb),
  (3546, .horizontal 18 ⟨1,98,1,83⟩, 0xcaf34cf5c62510c2bc50e16b6ef67d99dfabaca00bc85eb22f7830b0fb5afd40),
  (3565, .fixed 24 18, 0x80e2e63824ca8c86e92df8b21cba089693a8f3ec6280197169067d5f5c89f003),
  (3590, .fixed 32 18, 0x0d063d11e2a5abc3ae624e1aa64a72eec7b96fc227f397b242846e7f19499fc0)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Column.holds 18 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.X18
