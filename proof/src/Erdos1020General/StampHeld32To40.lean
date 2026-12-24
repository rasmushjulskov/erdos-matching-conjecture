import Erdos1020General.StampSlots1134
import Erdos1020General.StampSlots1890
import Erdos1020General.StampSlots1898
import Erdos1020General.StampSlots1906
import Erdos1020General.StampSlots1914
import Erdos1020General.StampSlots1922
import Erdos1020General.StampSlots1930
import Erdos1020General.StampSlots1938

namespace Erdos1020.Stamp.Dispatch.StampHeld32To40
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x3fffffffffffffc00000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots1134.held.join
    StampSlots1890.held).join
    (StampSlots1898.held.join
    StampSlots1906.held)).join
    ((StampSlots1914.held.join
    StampSlots1922.held).join
    (StampSlots1930.held.join
    StampSlots1938.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld32To40
