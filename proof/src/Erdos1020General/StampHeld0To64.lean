import Erdos1020General.StampHeld0To8
import Erdos1020General.StampHeld8To16
import Erdos1020General.StampHeld16To24
import Erdos1020General.StampHeld24To32
import Erdos1020General.StampHeld32To40
import Erdos1020General.StampHeld40To48
import Erdos1020General.StampHeld48To56
import Erdos1020General.StampHeld56To64

namespace Erdos1020.Stamp.Dispatch.StampHeld0To64
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 32768

theorem held : Collect.Held Atlas.declared issued 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000007ff8000000001ffffffff8000004000fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffff800007e7fffffffffffffe0000000007ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c0000000000000000000000000000000003fffffc0000000000000000000000000000 :=
  Collect.Held.cast (((StampHeld0To8.held.join
    StampHeld8To16.held).join
    (StampHeld16To24.held.join
    StampHeld24To32.held)).join
    ((StampHeld32To40.held.join
    StampHeld40To48.held).join
    (StampHeld48To56.held.join
    StampHeld56To64.held))) (by decide +kernel)

#print axioms held
end Erdos1020.Stamp.Dispatch.StampHeld0To64
