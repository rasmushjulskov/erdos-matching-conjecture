import Erdos1020General.StampFourMediumBase

/-! Generated row data for four-medium. -/
namespace Erdos1020.Stamp.FourMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 9 rows, 48 entries and 438 terms before sharing.

def u171 : Pocket.Fast.Batch := [line [16039559168,4865724478,6744768575],line [16073555968,16039411758,4865560647,6744670285,5000003646,6879035455],line [16106201088,16140095534,5167501383,7013060685,5234647102,7080419391],line [16173617152,16039727108,4865601609,6744719441,5368766526,7214682175],line [16207581184,16140410884,5167534153,7013109841,5536866366,7348875327],line [16240574464,16274264116,5738078283,7482974291,5805338686,7550005311],line [16307666996,5939314763,7617126483],line [16341917696,16374648894,6174060612,16408354885,16441839679,7885508678],line [16476102656,16508932158,6543294532,16542601285,16576118847,8187355206]]

theorem a171 : Numbered s 171 9 48 u171 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r171 : check markedFrame .four .medium pal 171 u171 = true :=
  by decide +kernel

theorem b171 : Interval .four .medium pal s 171 9 48 u171 :=
  Interval.direct r171 a171

def block0400 : Pocket.Fast.Batch :=
  u171

theorem proof0400 : Interval .four .medium pal s 171 9 48 block0400 := by
  unfold block0400
  with_reducible_and_instances exact b171

#print axioms proof0400
end Erdos1020.Stamp.FourMedium
