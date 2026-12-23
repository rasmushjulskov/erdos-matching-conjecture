import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY11

/-! The open queue entries of the low region at the matching parameter 11, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y11
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 11 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (406, .fixed 11 5, 0x065652fb545e9da67864ac212083ce5550308f89f3617a2fc2478c48b1a1989b),
  (407, .fixed 11 6, 0x89efa7c4bfab3b4b9c586f2733cbdc432972b5d471a5ea1063e56c14f00e9215),
  (408, .fixed 11 7, 0xb5a353c810ca33020b3db3cf15377b85723508621bf857882cf4b07a5d0f17b8),
  (409, .fixed 11 8, 0xef2bbc5286d3e3f30df4a136d0e0f119193b7ea3e04c3b2eadaa9642c6b8a557),
  (410, .fixed 11 9, 0xf1c47bfb14d6f33893eaa50c9db00598df0fe0a506e2d6a2e1f4520e46b92595),
  (411, .fixed 11 10, 0x078888235c3b3e556c7b5cf5930b1ef5162d12fd67f5c675ac9fa200a41beabd),
  (412, .fixed 11 11, 0xead91070d50b4853d65a6b5690eb854872cd33b93e17f40a2f8c2c2db5cda1e7),
  (413, .fixed 11 12, 0xf96c8f8c04f7e1c0ca91a6d1fbda8f6beae58e53e61cd95595806402ca950915),
  (414, .fixed 11 13, 0xe034b6786d10433e54ba13fdceac416d0993d4c9989fbd245cf7cf1e8ba9a87a),
  (415, .fixed 11 14, 0xaab5f020169c38f814aeea27a59a2cc1dcdcb83646d1ed4d26df5fa6483b90ff),
  (416, .fixed 11 15, 0x4311f390cccde6ce76d6fcd8d3b9d7af4b74fc6b94a8b96a14976a89f918e42c),
  (417, .fixed 11 16, 0x6f33370986441f8914e9b658aa87becd7381f065fc06b50b7e2b2b2b9502c573),
  (418, .fixed 11 17, 0xbe917baf24624122f48e02a6fdcbe69dfb7dbd8137121b2ecbdae75d2184d066),
  (419, .fixed 11 18, 0x094217e8139abf09b90f8567c0bfdc89851e420a2e7cd90fc77ea4ab36afb8f7),
  (420, .fixed 11 19, 0x3f95b4b76eac841cefc361c8af7c88333542f84074fc752e937036943c6142bf),
  (421, .fixed 11 20, 0x5806e82c2a728a06f6c8e9f35ca6850a6045f55d7be9d7c687b2ec440c9be4b8),
  (422, .fixed 11 21, 0x2e4989df8510447eeb57040cfd4cf28dd0e2bc44fb63f124741b4ea785eeb356),
  (423, .fixed 11 22, 0x1f012b251d09ad1bb24623947a9ced64f9bdffe49badd88fcb05c539691194c2),
  (424, .fixed 11 23, 0x7f2850e2f67d6ea53674d040e5dcec902caf3e4d23ecf6b6d13f9f2abaa9dbd8),
  (3900, .vertical 11 ⟨1,48,1,24⟩, 0x38ebd03c74051a57643d8f2daa3c87245e72c21f142398a401e22a7ac2e001e1),
  (3901, .vertical 11 ⟨1,60,1,49⟩, 0x836c57afb081bd75dae9b45efe89403a925c3e0bc17a98fdf11efa4ec5c8ec16),
  (3902, .vertical 11 ⟨3,784,13,784⟩, 0x2bf8e8d474b8ba65b57844517218bb795ee2b2af11e647f25638164c7bc0af37),
  (3903, .vertical 11 ⟨0,1,1,262⟩, 0x4e791adb3685611ec3423bcfb7f7b56f6bf2124c17bcffb1a489ab5e41c65630)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 11 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y11
