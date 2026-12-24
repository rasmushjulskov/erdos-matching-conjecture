import Erdos1020General.StampCornerSmallBase

/-! Generated row data for corner-small. -/
namespace Erdos1020.Stamp.CornerSmall
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 9 rows, 48 entries and 438 terms before sharing.

def u171 : Pocket.Fast.Batch := [line [16039653376,4865724478,6744772671],line [16074096640,16039415854,4865560647,6744674381,5000003646,6879051839],line [16106250240,16140103726,5167505479,7013060685,5234659390,7080423487],line [16173625344,16039739396,4865605705,6744735825,5368770622,7214690367],line [16207880192,16140460036,5167530057,7013113937,5536866366,7348879423],line [16240619520,16274243636,5738061899,7482974291,5805338686,7550005311],line [16307675188,5939306571,7617106003],line [16342458368,16374665278,6174068804,16408354885,16441835583,7885504582],line [16476422144,16508944446,6543290436,16542597189,16576114751,8187359302]]

theorem a171 : Numbered s 171 9 48 u171 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem r171 : check markedFrame .corner .small pal 171 u171 = true :=
  by decide +kernel

theorem b171 : Interval .corner .small pal s 171 9 48 u171 :=
  Interval.direct r171 a171

def block0400 : Pocket.Fast.Batch :=
  u171

theorem proof0400 : Interval .corner .small pal s 171 9 48 block0400 := by
  unfold block0400
  with_reducible_and_instances exact b171

#print axioms proof0400
end Erdos1020.Stamp.CornerSmall
