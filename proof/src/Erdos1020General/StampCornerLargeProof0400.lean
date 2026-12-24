import Erdos1020General.StampCornerLargeBase

/-! Generated row data for corner-large. -/
namespace Erdos1020.Stamp.CornerLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 9 rows, 48 entries and 438 terms before sharing.

def u171 : Pocket.Fast.Batch := [line [15166869504,4865736766,6644035647],line [15201431552,15166742574,4865568839,6643933261,5000052798,6778224703],line [15234494464,15267921966,5167530055,6912397389,5234704446,6979383359],line [15301029888,15166918660,4865597513,6643978321,5368778814,7113707583],line [15335333888,15268286468,5167554633,6912438353,5536907326,7247855679],line [15368638464,15401959476,5738086475,7382118483,5805375550,7449378879],line [15435202612,5939310667,7516221523],line [15469895680,15502458942,6174101572,15536017477,15569326143,7784685638],line [15166865408,15603163198,6476144708,15636516933,15670374463,8019738694]]

theorem a171 : Numbered s 171 9 48 u171 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r171 : check markedFrame .corner .large pal 171 u171 = true :=
  by decide +kernel

theorem b171 : Interval .corner .large pal s 171 9 48 u171 :=
  Interval.direct r171 a171

def block0400 : Pocket.Fast.Batch :=
  u171

theorem proof0400 : Interval .corner .large pal s 171 9 48 block0400 := by
  unfold block0400
  with_reducible_and_instances exact b171

#print axioms proof0400
end Erdos1020.Stamp.CornerLarge
