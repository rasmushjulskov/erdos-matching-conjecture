import Erdos1020General.StampSlots216
import Erdos1020General.StampSlots238
import Erdos1020General.StampSlots256
import Erdos1020General.StampSlots262
import Erdos1020General.StampSlots894
import Erdos1020General.StampSlots899
import Erdos1020General.StampSlots904
import Erdos1020General.StampSlots909

namespace Erdos1020.Stamp.Dispatch.StampHeld272To280
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x3fffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc035f80075000000000000000000000000000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots216.held.join
    StampSlots238.held).join
    (StampSlots256.held.join
    StampSlots262.held)).join
    ((StampSlots894.held.join
    StampSlots899.held).join
    (StampSlots904.held.join
    StampSlots909.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld272To280
