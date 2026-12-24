import Erdos1020General.StampSlots1069
import Erdos1020General.StampSlots1077
import Erdos1020General.StampSlots1085
import Erdos1020General.StampSlots1093
import Erdos1020General.StampSlots1101
import Erdos1020General.StampSlots1109
import Erdos1020General.StampSlots1117
import Erdos1020General.StampSlots1125

namespace Erdos1020.Stamp.Dispatch.StampHeld24To32
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x3e7fffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots1069.held.join
    StampSlots1077.held).join
    (StampSlots1085.held.join
    StampSlots1093.held)).join
    ((StampSlots1101.held.join
    StampSlots1109.held).join
    (StampSlots1117.held.join
    StampSlots1125.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld24To32
