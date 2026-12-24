import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY10

/-! The open queue entries of the low region at the matching parameter 10, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y10
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 10 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (387, .fixed 10 5, 0x5c623ef5a178cc6f733002b7bd789e8d8e465db5436f9d13c307751741e715e4),
  (388, .fixed 10 6, 0x4d6b8df5279629e6f8a9482956da3d0c43c83cf321ddd2ce50acefc295e52a9f),
  (389, .fixed 10 7, 0x19be1deb1868f5f76c3257671dfc275f300b8dd91e577f64c088d5150acdc44a),
  (390, .fixed 10 8, 0x357bd5527576a46d75a871495d12e91237f8824fe5cfdf595122792f685eaf64),
  (391, .fixed 10 9, 0x2d9ed285726d1d555b708b26b21c46482d80172d824cf504709dcf38cb776c12),
  (392, .fixed 10 10, 0x7a9c6cff717742f6d36b10e3d6adc6275a203d0a8821e9848a4b45e31258e8bc),
  (393, .fixed 10 11, 0x300f743487dad4df4eff1daac041c8d996d9764c5ebd6721d9fb5daad686bc98),
  (394, .fixed 10 12, 0x760c6b4f505c5ecf842940e61f2d14cc320a740136350705e44dc1343bff6703),
  (395, .fixed 10 13, 0x8f3e3c68fdc42929a01db48b0258a1bb2449c6833a6209da428ccf1cd9a69f2f),
  (396, .fixed 10 14, 0x00662784b608cbc79c857ac5117d6ffae7278fb666553b4e2e28d0e3845d8828),
  (397, .fixed 10 15, 0x7888b7adf603fb5a1d19c71ff3a089d231625bc6f6ac83ff52df7b7ce191deaf),
  (398, .fixed 10 16, 0x7ff97c58d93e66c4999ebfc036732f0ab550fac54186e08928855b47def5c88b),
  (399, .fixed 10 17, 0x10cb4fe3b3873c2478febfcc21c00ea32450dc1cdcf88d2c158c5c4c02236ed9),
  (400, .fixed 10 18, 0x83eb461f55b98060cb0f31a73b087cfc212ddb30031c5de016708e88a01bcfec),
  (401, .fixed 10 19, 0x5c0ce8ac06ed6791c381636e104cd0175779712ac9fb8626c8716d840d31b71e),
  (402, .fixed 10 20, 0x769237d5cb6080330ca021a86adb3ebcaa2a06a7d03f6a919677ee7c9dc92a63),
  (403, .fixed 10 21, 0x207fc76c72bd41c96ef66df56176bfbd8cf843b66e81ad79e0d6bdb124e261bf),
  (404, .fixed 10 22, 0xc277af512231f0f8b3d54768255c77fe0ff122c74e296ce0f32d72bb2650a62d),
  (405, .fixed 10 23, 0xc7e52c5ebd8a26013de5c218c6a693b5b44e9c0724f6ff4d9e70cb870da1c47e),
  (3896, .vertical 10 ⟨1,48,1,24⟩, 0x3cdf9db5027bed2973e892ed616ce9aa5727adba4763c6736adeb4ee7bd8175f),
  (3897, .vertical 10 ⟨1,60,1,49⟩, 0x6704c8e2fbbf314b840972a2bec2896efb5e6d1d73a27bd73523ed2fb5a7c6f1),
  (3898, .vertical 10 ⟨3,784,13,784⟩, 0x836932019e987c258279863a061fe7b4764dca881b955271f83fe35991c35ba3),
  (3899, .vertical 10 ⟨0,1,1,262⟩, 0x67b8b788003678bfd7e21460ca928884af0a1bd2ac344df9dd65c1810f4a31ac)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 10 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y10
