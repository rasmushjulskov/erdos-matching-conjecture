import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY20

/-! The open queue entries of the low region at the matching parameter 20, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y20
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 20 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (577, .fixed 20 5, 0xb6ba17b8412b692d1d5023ced9deaf8dbea486f7f73a22a49ad2e4c18a1d2cdb),
  (578, .fixed 20 6, 0x53c6e85d30b97de87851cfdc51748280097f428eacb644c24fb7af2978b5cb78),
  (579, .fixed 20 7, 0xe9212d341246319ef556816ba2f58e78e49701aa2c40a8471d6bf35659381365),
  (580, .fixed 20 8, 0x08fd489ef95d56e64fcbedc2da0d6d037ab7e281d6058a4ed4027f7093b39596),
  (581, .fixed 20 9, 0x3cc555ae49536a5ca0e260824a9d3a770d5315c5ba1a0c5c8f35e553d8fbfbbf),
  (582, .fixed 20 10, 0x033750987b0c55987a1a9a177a74a5426bc89fa237baf3773155bcd06ba20e07),
  (583, .fixed 20 11, 0x1201fe474361ada1ed53d93c6bf1978e506c26665b81d5cc5eb6bf601551fd4d),
  (584, .fixed 20 12, 0x191236b2d92cc14029cf685740656cbdfe64d9cf4d7cd70e921596e42e029e64),
  (585, .fixed 20 13, 0x94366f543488d9fccda0ffe852e24b429bd1f6835915bace3cb06efca4bbc82b),
  (586, .fixed 20 14, 0x761189e6ae53ad89bcaf872cd0e734f0cfbd67f4e4fc57cf1cf459ac996309f2),
  (587, .fixed 20 15, 0x4588bb36cb2013c06a716efa615fe33caf199bafad3f0997b345e8cb9d29e7a0),
  (588, .fixed 20 16, 0xd19ba3cfd1651f8582545fc9961aff7dfd89d0f303efb0f89a240aea9224942b),
  (589, .fixed 20 17, 0xc39f1fe85145e9199183c9e622581c2735110eb93f6e0fdc2cd90b2afca2db07),
  (590, .fixed 20 18, 0x4e6241fd58965576f3024825574d817ea15a5edf635b988153830f39e9e5fcb8),
  (591, .fixed 20 19, 0xd384c054019793c774bbfcf426a98ca90ff7d2dfe3f67c79fe980f31c9f77468),
  (592, .fixed 20 20, 0x858f4fcc52e91b2f80a4f67bc22604a24c84a2f4440334dd18c2394677eb8d8e),
  (593, .fixed 20 21, 0x059d7f3950e8b087d474ae29a497df4c9f933bfd9c7ebd02232efd040ebf3d55),
  (594, .fixed 20 22, 0x99a9f5f400602f3b1e2aef901423b6e401a0612ff832b77efa8c0ee33d23bbfa),
  (595, .fixed 20 23, 0x1a16014fbea63328f9e888da2dfeed291a31d904e4000aef2b719035f9a68a75),
  (3936, .vertical 20 ⟨1,48,1,24⟩, 0x5c3820677bf86eec41bc7ff1375c872e5665706f2cd1d4f111f87c5db961b966),
  (3937, .vertical 20 ⟨1,52,1,49⟩, 0xcfd3d29fa24ddfaaa9d5e648b1d4b46870e4441ee5afccf06805d64b69e34235),
  (3938, .vertical 20 ⟨1,784,15,784⟩, 0x6240836e3b76609f89574d839dfb533af7e7389511535891fa7f3c18ec116425),
  (3939, .vertical 20 ⟨0,1,1,785⟩, 0xfeed1cf9eb5ade75cc6ec8ea59b698d1a34d234aa270381957ef3caf2b3c7abe)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 20 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y20
