import Erdos1020General.StampSlots693
import Erdos1020General.StampSlots697
import Erdos1020General.StampSlots701
import Erdos1020General.StampSlots705
import Erdos1020General.StampSlots709
import Erdos1020General.StampSlots713
import Erdos1020General.StampSlots717
import Erdos1020General.StampSlots721

namespace Erdos1020.Stamp.Dispatch.StampHeld88To96
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x1fffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots693.held.join
    StampSlots697.held).join
    (StampSlots701.held.join
    StampSlots705.held)).join
    ((StampSlots709.held.join
    StampSlots713.held).join
    (StampSlots717.held.join
    StampSlots721.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld88To96
