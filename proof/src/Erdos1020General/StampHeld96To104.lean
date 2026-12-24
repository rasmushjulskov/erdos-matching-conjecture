import Erdos1020General.StampSlots725
import Erdos1020General.StampSlots729
import Erdos1020General.StampSlots733
import Erdos1020General.StampSlots737
import Erdos1020General.StampSlots741
import Erdos1020General.StampSlots745
import Erdos1020General.StampSlots749
import Erdos1020General.StampSlots1526

namespace Erdos1020.Stamp.Dispatch.StampHeld96To104
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x800000000000000000000000000000000000000000000000003e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027fffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  Collect.Held.cast (((StampSlots725.held.join
    StampSlots729.held).join
    (StampSlots733.held.join
    StampSlots737.held)).join
    ((StampSlots741.held.join
    StampSlots745.held).join
    (StampSlots749.held.join
    StampSlots1526.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld96To104
