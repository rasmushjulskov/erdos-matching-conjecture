import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY19

/-! The open queue entries of the low region at the matching parameter 19, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y19
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 19 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (558, .fixed 19 5, 0x7af81ec3e8cd6e804b07a2553f0d6dc7c671ba7f3a0de4a0fd1dfeaa8a38884f),
  (559, .fixed 19 6, 0x08b3a992ea635f9d72bf28c59cf358783fe59fb61b9b54e25841d66bfcaf1d94),
  (560, .fixed 19 7, 0xbefd9888b131aed29b7abde2242fec6f5df982897d48f32781b69e83005717d2),
  (561, .fixed 19 8, 0x48bf794674c43b4a924ea8d051b2d3b4f173bb3d69eb751e709a3e2817e7cf68),
  (562, .fixed 19 9, 0x6360ac2a45605d45f00c6b343a998b69ae5097df50e4be43442dc90581180a2e),
  (563, .fixed 19 10, 0x3fcf0a1fa3f4c7d014ae25acac715e672666d2f6e00187341c0c321bf0811c34),
  (564, .fixed 19 11, 0xaabdfcd29a7ebd9ab5732a900da97fbc18b80af8da4b31709476a4b0b2c2bc35),
  (565, .fixed 19 12, 0x498b1f396492e744350e8d63cfe17cef95edc066a3a16cd8b68c5fbaf2a52ec3),
  (566, .fixed 19 13, 0x66f74869104c353bcdba6524d37b811f52235978d1f26fc2c226076b5a27303d),
  (567, .fixed 19 14, 0xd5f2993461135e12056b5ca136234eebf4a7a99f3c9738a14cdf4198dbb8ee58),
  (568, .fixed 19 15, 0x19a8e5a1dabfa3a0395f3f7e9eec1f776d5d714cfd3cab1f6d192b8c7d762e74),
  (569, .fixed 19 16, 0xecd6e8c8060a041eeb18087fa062974cdfa986400e0c9afdf6bc7327137289b0),
  (570, .fixed 19 17, 0xd99d024aa0b4aa6ad4b5aeb5726b4d01eec70e68d05c00b399205b4ac6d4b83f),
  (571, .fixed 19 18, 0xdc46e678118660eda65bd65589ccc7f7d36b5d2ae9f0d57b4bd6b5019f3bb36b),
  (572, .fixed 19 19, 0xdae6cf011fdb725171f3e2f521695e0e1bbb24b675513fabe73a7deb0877380e),
  (573, .fixed 19 20, 0x180e5df38d85b599f038ff052a61e927a6b210d997c544407ca9ac06200bbf79),
  (574, .fixed 19 21, 0x39c113a110e7c9bbffc3592cf17051294091fc6751d729bc587fd41ffc922ef8),
  (575, .fixed 19 22, 0xcc91a6d1fbf137ca1dfb09fe2ba3bacdea0e69fd836c3948a8641d5ed37d9704),
  (576, .fixed 19 23, 0x8f6842f785546916285bfb42ce9b318c0423adae2dbba36cec77945ff5c65e70),
  (3932, .vertical 19 ⟨1,48,1,24⟩, 0x4fe5b34c673f66e7732fd771e7883d2301ae16c65851e13d5a6a5747dd0dea9a),
  (3933, .vertical 19 ⟨1,52,1,49⟩, 0xa658acb97501751cc0da57824c40aecd6eeb32bc356ccc5b3720b31a1947cbaf),
  (3934, .vertical 19 ⟨1,784,15,784⟩, 0xc869601634aa4e38cb606a5879293bf47423de82b20e179453c4225392c96dd6),
  (3935, .vertical 19 ⟨0,1,1,785⟩, 0xe7d3982100dd6f3e3df307f63c07b2cf0c527c5296fbec3ef42d1555ee38a713)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 19 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y19
