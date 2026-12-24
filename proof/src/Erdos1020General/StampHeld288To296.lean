import Erdos1020General.StampSlots1681
import Erdos1020General.StampSlots1689
import Erdos1020General.StampSlots1697
import Erdos1020General.StampSlots1705
import Erdos1020General.StampSlots1713
import Erdos1020General.StampSlots1721
import Erdos1020General.StampSlots1763
import Erdos1020General.StampSlots1771

namespace Erdos1020.Stamp.Dispatch.StampHeld288To296
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x7ffffe000000007fffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots1681.held.join
    StampSlots1689.held).join
    (StampSlots1697.held.join
    StampSlots1705.held)).join
    ((StampSlots1713.held.join
    StampSlots1721.held).join
    (StampSlots1763.held.join
    StampSlots1771.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld288To296
