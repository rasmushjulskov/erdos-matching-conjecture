import Erdos1020General.StampGridMediumBase

/-! Generated row data for grid-medium. -/
namespace Erdos1020.Stamp.GridMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 9 rows, 48 entries and 438 terms before sharing.

def u171 : Pocket.Fast.Batch := [line [16039645184,4865683518,6744748095],line [16074092544,16039395374,4865564743,6744674381,4999966782,6879019071],line [16106250240,16140099630,5167505479,7013064781,5234630718,7080415295],line [16173596672,16039505924,4865581129,6744727633,5368766526,7214686271],line [16207900672,16140201988,5167517769,7013109841,5536829502,7348879423],line [16240603136,16274264116,5738061899,7482970195,5805301822,7549984831],line [16307691572,5939314763,7617106003],line [16342392832,16374648894,6174060612,16408342597,16441827391,7885504582],line [16476442624,16508915774,6543282244,16542584901,16576090175,8187347014]]

theorem a171 : Numbered s 171 9 48 u171 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r171 : check markedFrame .grid .medium pal 171 u171 = true :=
  by decide +kernel

theorem b171 : Interval .grid .medium pal s 171 9 48 u171 :=
  Interval.direct r171 a171

def block0400 : Pocket.Fast.Batch :=
  u171

theorem proof0400 : Interval .grid .medium pal s 171 9 48 block0400 := by
  unfold block0400
  with_reducible_and_instances exact b171

#print axioms proof0400
end Erdos1020.Stamp.GridMedium
