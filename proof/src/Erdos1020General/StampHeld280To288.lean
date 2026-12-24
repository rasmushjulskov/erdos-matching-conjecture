import Erdos1020General.StampSlots914
import Erdos1020General.StampSlots919
import Erdos1020General.StampSlots924
import Erdos1020General.StampSlots929
import Erdos1020General.StampSlots934
import Erdos1020General.StampSlots939
import Erdos1020General.StampSlots1556
import Erdos1020General.StampSlots1564

namespace Erdos1020.Stamp.Dispatch.StampHeld280To288
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x18000000000000000000000000003fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots914.held.join
    StampSlots919.held).join
    (StampSlots924.held.join
    StampSlots929.held)).join
    ((StampSlots934.held.join
    StampSlots939.held).join
    (StampSlots1556.held.join
    StampSlots1564.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld280To288
