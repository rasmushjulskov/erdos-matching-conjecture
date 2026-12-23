import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY15

/-! The open queue entries of the low region at the matching parameter 15, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y15
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 15 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (482, .fixed 15 5, 0xef53e27a395f8790d0e0601f3fc1bd0073cb95ffbaf0ece1af5837ea5f993aa3),
  (483, .fixed 15 6, 0x15d04dd7874e8c90935d0605b73ddd86ec203e412cc9eac690cd39602156d333),
  (484, .fixed 15 7, 0xc624c94c915fd7a46bb01756970973e3dee8017746cdc6abb3d5a3ee59d18f8e),
  (485, .fixed 15 8, 0xc38a98e4e73a276da1c3e4d8889a04103f068c21d83380183be8e2b21780ed38),
  (486, .fixed 15 9, 0xb644aba166d28f724c450c028e0831ae2bc42247cf53759160cd904409714331),
  (487, .fixed 15 10, 0x74dca309a7854449c49ae1c47bf886b4098a7ab7bd718f0d1e054fe49cc0841b),
  (488, .fixed 15 11, 0xe0d7393b78859fdbc6bee8dc46036724430a9e8e0262c9c2172a46f2273e7018),
  (489, .fixed 15 12, 0x87f216a9b9711f17a901122814ca6fd4c4fcad9d380326b4c6b394abbecbc510),
  (490, .fixed 15 13, 0xec9c3a25c2ad0ccd8d1e864c93e4c75e0437ca04e6d670b82f35fbd41db56355),
  (491, .fixed 15 14, 0x3055542fca644c40c61e3c09867a275fabd441a1ef4a728b912b584e5946c125),
  (492, .fixed 15 15, 0x88c87511bcaa2ac74adf42f4b97981735ab93b5e74fd72d787cfed2f24684abf),
  (493, .fixed 15 16, 0x0a6b07bb555e1f0fab253f8b6383245d8dacf4a746c5a920df2a1e82a2105303),
  (494, .fixed 15 17, 0x6bffefe7687176fa1644967069304e3c0b0ca8de8a45093f341af55257b5e756),
  (495, .fixed 15 18, 0x735dc7c4a48a460f9a8d4a1b246eecafe1421363f3dce351e984da878722f59b),
  (496, .fixed 15 19, 0xc0e1e58ff03a97a3819c7797f9b5cac5291a709a0078932f1095f91e34c20046),
  (497, .fixed 15 20, 0x35d7f1699845ef836bf8e1919cef390502675a46bd9dd7b89781c0d119ef6924),
  (498, .fixed 15 21, 0xf98d37553027491db64d82be991ed5598c250ed4441512cb09206cee8db6d3de),
  (499, .fixed 15 22, 0xda60931559b80f27ac15642b7e981fc41f1e625e6045a539c412f3de34a9d8ab),
  (500, .fixed 15 23, 0xdf74cf5eaa14fe76c96c14087a16c2915c78f3b493dfefdf00c391ad75a11cde),
  (3916, .vertical 15 ⟨1,48,1,24⟩, 0xb5f43e1f1f3fc87125965c185a4d0265057b24ba7491641da36d43a04e70d5bf),
  (3917, .vertical 15 ⟨1,55,1,49⟩, 0xeb6ff816ed85ebfe482edb6b4442e2dc6df997d39d4f526cbf32e0fb4da5f03f),
  (3918, .vertical 15 ⟨1,392,1,56⟩, 0x2faebfdbbd821a76d6c3c760c79a4c4732e0bbcacdc622119e5d835cb81a18da),
  (3919, .vertical 15 ⟨0,1,1,393⟩, 0x89161c17a716de7fcd66e3595e59f3b8dbe8b90b367b2c2959fd2de917dbdcf1)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 15 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y15
