import Erdos1020General.StampSlots274
import Erdos1020General.StampSlots654
import Erdos1020General.StampSlots658
import Erdos1020General.StampSlots999
import Erdos1020General.StampSlots1007
import Erdos1020General.StampSlots1015
import Erdos1020General.StampSlots1826
import Erdos1020General.StampSlots1834

namespace Erdos1020.Stamp.Dispatch.StampHeld0To8
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x3fffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffff000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots274.held.join
    StampSlots654.held).join
    (StampSlots658.held.join
    StampSlots999.held)).join
    ((StampSlots1007.held.join
    StampSlots1015.held).join
    (StampSlots1826.held.join
    StampSlots1834.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld0To8
