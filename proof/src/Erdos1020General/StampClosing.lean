import Erdos1020General.StampLow65Final
import Erdos1020General.StampHeld0To64
import Erdos1020General.StampHeld64To128
import Erdos1020General.StampHeld128To192
import Erdos1020General.StampHeld192To256
import Erdos1020General.StampHeld256To320
import Erdos1020General.StampHeld320To328
import Erdos1020General.StampHeld328To336
import Erdos1020General.StampHeld336To344
import Erdos1020General.StampHeld344To352
import Erdos1020General.StampHeld352To360
import Erdos1020General.StampHeld360To368
import Erdos1020General.StampSlots4127
import Erdos1020General.StampSlots4134
import Erdos1020General.StampSlots4141
import Erdos1020General.StampSlots4148

namespace Erdos1020.Stamp.Dispatch.StampClosing
open Link Slice
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

def bits : ℕ := 0x1fffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000ffffffffffffffff80000ffffffffffffffffffffffffffc0000000007fc1fffffffffc00000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00001f807fffffffffffff8000000001ffffffff8000007ffffc00003e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffff800007e7fffffffffffffe0000000007ffffffff0000000001ffffffffffffffffffffffffffffffffff800000000000000de7fffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c03ffc035f8007ffffffffffffffffffffffffffc0000000000000000000000000000

theorem held : Collect.Held Atlas.declared issued bits :=
  Collect.Held.cast (((StampHeld0To64.held.join
    (StampHeld64To128.held.join
    StampHeld128To192.held)).join
    ((StampHeld192To256.held.join
    StampHeld256To320.held).join
    (StampHeld320To328.held.join
    StampHeld328To336.held))).join
    (((StampHeld336To344.held.join
    StampHeld344To352.held).join
    (StampHeld352To360.held.join
    StampHeld360To368.held)).join
    ((StampSlots4127.held.join
    StampSlots4134.held).join
    (StampSlots4141.held.join
    StampSlots4148.held)))) (by decide +kernel)

/-- Slots that the cut needs and that have no proof here. -/
def outstanding : List ℕ := Collect.rest (LowLine.LowLineFourJoin.later) bits

theorem wanted_slots : LowLine.LowLineFourJoin.later = List.range' 114 109 ++ List.range' 235 6 ++ List.range' 242 1 ++ List.range' 244 2 ++ List.range' 254 12 ++ List.range' 274 4 ++ List.range' 653 98 ++ List.range' 753 4 ++ List.range' 758 2 ++ List.range' 819 138 ++ List.range' 996 35 ++ List.range' 1069 58 ++ List.range' 1129 6 ++ List.range' 1155 19 ++ List.range' 1525 5 ++ List.range' 1550 21 ++ List.range' 1595 34 ++ List.range' 1667 56 ++ List.range' 1731 6 ++ List.range' 1757 1672 ++ List.range' 3594 39 ++ List.range' 3638 9 ++ List.range' 3686 106 ++ List.range' 3811 65 ++ List.range' 3952 197 := by decide +kernel
theorem pending_count : outstanding.length = 0 := by decide +kernel

theorem resumed (s : Signed Atlas.declared issued outstanding) :
    Signed Atlas.declared issued (LowLine.LowLineFourJoin.later) :=
  held.resume s

theorem final_problem (s : Signed Atlas.declared issued outstanding) :
    Problem :=
  Erdos1020.Stamp.Dispatch.StampLow65.final_problem (resumed s)

theorem exact_problem (s : Signed Atlas.declared issued outstanding) (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) :=
  Erdos1020.Stamp.Dispatch.StampLow65.exact_problem (resumed s) r hr n k hk hrk

theorem all_sizes (s : Signed Atlas.declared issued outstanding) (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    EMCStatement r k :=
  Erdos1020.Stamp.Dispatch.StampLow65.all_sizes (resumed s) r k hr hk

theorem extremizers (s : Signed Atlas.declared issued outstanding) {n k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) {F : Family n} (u : ∀ X ∈ F, X.card = r) :
    (¬ F.HasHypergraphMatching k ∧ F.card = f n r k) ↔ Rigidity.Winners k r F :=
  Erdos1020.Stamp.Dispatch.StampLow65.extremizers (resumed s) hk hr u

#print axioms held
#print axioms wanted_slots
#print axioms pending_count
#print axioms resumed
#print axioms final_problem
#print axioms exact_problem
#print axioms all_sizes
#print axioms extremizers
end Erdos1020.Stamp.Dispatch.StampClosing
