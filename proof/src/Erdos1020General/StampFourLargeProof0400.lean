import Erdos1020General.StampFourLargeBase

/-! Generated row data for four-large. -/
namespace Erdos1020.Stamp.FourLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 9 rows, 48 entries and 438 terms before sharing.

def u171 : Pocket.Fast.Batch := [line [15166840832,4865736766,6644043839],line [15200899072,15166758958,4865577031,6643925069,5000052798,6778236991],line [15234203648,15267926062,5167521863,6912389197,5234688062,6979391551],line [15301029888,15166918660,4865601609,6643966033,5368787006,7113711679],line [15335034880,15268323332,5167554633,6912430161,5536907326,7247872063],line [15368388608,15401971764,5738090571,7382122579,5805375550,7449387071],line [15435182132,5939302475,7516217427],line [15469379584,15502463038,6174109764,15536021573,15569334335,7784697926],line [15166836736,15603163198,6476144708,15636512837,15670362175,8019742790]]

theorem a171 : Numbered s 171 9 48 u171 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r171 : check markedFrame .four .large pal 171 u171 = true :=
  by decide +kernel

theorem b171 : Interval .four .large pal s 171 9 48 u171 :=
  Interval.direct r171 a171

def block0400 : Pocket.Fast.Batch :=
  u171

theorem proof0400 : Interval .four .large pal s 171 9 48 block0400 := by
  unfold block0400
  with_reducible_and_instances exact b171

#print axioms proof0400
end Erdos1020.Stamp.FourLarge
