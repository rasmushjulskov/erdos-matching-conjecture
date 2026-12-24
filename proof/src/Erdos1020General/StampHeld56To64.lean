import Erdos1020General.StampSlots130
import Erdos1020General.StampSlots677
import Erdos1020General.StampSlots681
import Erdos1020General.StampSlots685
import Erdos1020General.StampSlots1161
import Erdos1020General.StampSlots1169
import Erdos1020General.StampSlots1553
import Erdos1020General.StampSlots1671

namespace Erdos1020.Stamp.Dispatch.StampHeld56To64
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x7ff8000000000000000000000004000fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots130.held.join
    StampSlots677.held).join
    (StampSlots681.held.join
    StampSlots685.held)).join
    ((StampSlots1161.held.join
    StampSlots1169.held).join
    (StampSlots1553.held.join
    StampSlots1671.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld56To64
