import Erdos1020General.StampSlots661
import Erdos1020General.StampSlots665
import Erdos1020General.StampSlots1016
import Erdos1020General.StampSlots1024
import Erdos1020General.StampSlots1596
import Erdos1020General.StampSlots1842
import Erdos1020General.StampSlots1850
import Erdos1020General.StampSlots1858

namespace Erdos1020.Stamp.Dispatch.StampHeld8To16
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x3fffffc00000000000000000000000000000000000000000000000000000000000ff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots661.held.join
    StampSlots665.held).join
    (StampSlots1016.held.join
    StampSlots1024.held)).join
    ((StampSlots1596.held.join
    StampSlots1842.held).join
    (StampSlots1850.held.join
    StampSlots1858.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld8To16
