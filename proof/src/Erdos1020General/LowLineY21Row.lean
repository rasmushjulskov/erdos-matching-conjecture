import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY21

/-! The open queue entries of the low region at the matching parameter 21, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y21
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 21 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (596, .fixed 21 5, 0x9c6d31b4003285f30220de1e25df98838ed0224613617d29417f9dbc287d6559),
  (597, .fixed 21 6, 0xde6fa35845c86ddfb6e41bc7429f565a9fc3eb2aeab75db1c5b83fd752e6788d),
  (598, .fixed 21 7, 0xb938da2d3e1f9eb3919074ac48bcc6f2b51b0dfb6019146902c0c8f22dc9dcaf),
  (599, .fixed 21 8, 0x89a3f5e84f2bb9fecb4e9e509edeba4e1010b60b6cf78187133238cf0868ca43),
  (600, .fixed 21 9, 0xcc382d3a3a6f653592f45f9d9ef5d2aec36335ad34f8e84c7631cff051e0c22c),
  (601, .fixed 21 10, 0xd959d52179576d27bbe838918a1354af98084f789b6d97f9fdd1f9c3b0d09124),
  (602, .fixed 21 11, 0x9b2956e3bed1ec34154ebd5e2b61c9de1fe6367bb05635b32965ec3ce88a800a),
  (603, .fixed 21 12, 0x2b7bb307d66746d612422c8f5751e48526f1927ef2d5041ecaf14ec5cdb9c82d),
  (604, .fixed 21 13, 0x7394e112ac7ced207ed7d9c0789e5899d85e7777f3b7e1583f0bdc8a9480771a),
  (605, .fixed 21 14, 0xe0fb71211dd6fe253713c74292991cf86643e4b52d2d5f80b7f531e9150649df),
  (606, .fixed 21 15, 0x0684d88c77ff304579af339eb2e445031ac8d9fac0b6c9984cad22704b874ae4),
  (607, .fixed 21 16, 0x7939eced01957fc2707526cd05452a47a930e7da3655e0aa84bf152134a2e586),
  (608, .fixed 21 17, 0x7f3ca00efc917267d52fe4113114cca9a2dd194c1be528a8fef33c930b60f5fe),
  (609, .fixed 21 18, 0x7a1f8d214b6f66fc4b1efed381cf91f2ab9e9e8aceac30cc4a2956b85c69b827),
  (610, .fixed 21 19, 0xb4f0e4fbca2c323715266e2218771cf1170ab3af3e7fd96eb791ea7e3b089d85),
  (611, .fixed 21 20, 0xba92be30693643aae35c45357cf36b3da8c27f58ba53a5f4d2fd2f7280af9c47),
  (612, .fixed 21 21, 0xe3972ff7c094d98f79acf04890e99df1d414ad93de98a661b73520e865ed937f),
  (613, .fixed 21 22, 0x8877ad355f457289c207b473ded2274225e8da9eba6ed70ffb98565ced062fc7),
  (614, .fixed 21 23, 0x9249154058206dd087eabfd65593ddc7159e3eb7808854552fbfe7b4975de46e),
  (3940, .vertical 21 ⟨1,48,1,24⟩, 0x070a76117889df593433e0a0a407d82120b6107ef657129bb4638827134339e8),
  (3941, .vertical 21 ⟨1,52,1,49⟩, 0x87987589a073c0819f85b9863edc7ccf984c6652856aa12c1178eec6027d95a4),
  (3942, .vertical 21 ⟨1,784,15,784⟩, 0x6c1d44cb3eaaea60ec21f3ec13c0a67fd7e42b0fd1b126c866db4b6f95283d88),
  (3943, .vertical 21 ⟨0,1,1,785⟩, 0x1a52f5110b3005cbcb944e4609da40b342ffe1532bd762d961a716f535e96ad8)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 21 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y21
