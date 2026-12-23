import Erdos1020General.StampSlots830
import Erdos1020General.StampSlots834
import Erdos1020General.StampSlots838
import Erdos1020General.StampSlots842
import Erdos1020General.StampSlots846
import Erdos1020General.StampSlots850
import Erdos1020General.StampSlots854
import Erdos1020General.StampSlots858

namespace Erdos1020.Stamp.Dispatch.StampHeld120To128
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x3fffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots830.held.join
    StampSlots834.held).join
    (StampSlots838.held.join
    StampSlots842.held)).join
    ((StampSlots846.held.join
    StampSlots850.held).join
    (StampSlots854.held.join
    StampSlots858.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld120To128
