import Erdos1020General.StampYLargeBase

/-! Generated row data for y-large. -/
namespace Erdos1020.Stamp.YLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 9 rows, 48 entries and 438 terms before sharing.

def u171 : Pocket.Fast.Batch := [line [15166844928,4865695806,6644015167],line [15201337344,15166754862,4865568839,6643925069,5000020030,6778208319],line [15234441216,15267913774,5167517767,6912393293,5234675774,6979383359],line [15301021696,15166857220,4865577033,6643961937,5368778814,7113699391],line [15335272448,15268257796,5167534153,6912426065,5536874558,7247859775],line [15368515584,15401963572,5738098763,7382114387,5805350974,7449354303],line [15435210804,5939318859,7516213331],line [15469817856,15502417982,6174097476,15536021573,15569326143,7784681542],line [15166840832,15603122238,6476124228,15636496453,15670358079,8019742790]]

theorem a171 : Numbered s 171 9 48 u171 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r171 : check markedFrame .y .large pal 171 u171 = true :=
  by decide +kernel

theorem b171 : Interval .y .large pal s 171 9 48 u171 :=
  Interval.direct r171 a171

def block0400 : Pocket.Fast.Batch :=
  u171

theorem proof0400 : Interval .y .large pal s 171 9 48 block0400 := by
  unfold block0400
  with_reducible_and_instances exact b171

#print axioms proof0400
end Erdos1020.Stamp.YLarge
