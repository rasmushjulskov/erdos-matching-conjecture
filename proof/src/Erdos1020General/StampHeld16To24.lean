import Erdos1020General.StampSlots669
import Erdos1020General.StampSlots673
import Erdos1020General.StampSlots1604
import Erdos1020General.StampSlots1612
import Erdos1020General.StampSlots1620
import Erdos1020General.StampSlots1866
import Erdos1020General.StampSlots1874
import Erdos1020General.StampSlots1882

namespace Erdos1020.Stamp.Dispatch.StampHeld16To24
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x3fffffc00000000000000000000000000000000000000000000000000000000000ffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots669.held.join
    StampSlots673.held).join
    (StampSlots1604.held.join
    StampSlots1612.held)).join
    ((StampSlots1620.held.join
    StampSlots1866.held).join
    (StampSlots1874.held.join
    StampSlots1882.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld16To24
