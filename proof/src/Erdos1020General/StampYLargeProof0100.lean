import Erdos1020General.StampYLargeBase

/-! Generated row data for y-large. -/
namespace Erdos1020.Stamp.YLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 34 rows, 74 entries and 1070 terms before sharing.

def u16 : Pocket.Fast.Batch := [line [3758211124],line [3758207028,3791728693],line [12341,3791720502],line [3825438772],line [3860066304,3892518958,3926302772],line [3960184832,3993477172,4026564663],line [4060471348,8245],line [3860062208,3892514862,3791724597],line [3960180736,4093698101,3791659064],line [4060467252,12342],line [3860058112,3892510766,3791716406],line [3960176640,4093681718,3791687737],line [3926159415,53306],line [131076,4127567927,3791986746],line [4160880699,4194328637,4228177972,3758125116,4261519413,3926233146],line [4295000116,3758121020,2415947829,3926229050],line [3960172544,3993473076,3926224954],line [57406],line [118784,3791982654],line [45119],line [114688,3791986751],line [8256],line [110592,3791765568],line [16449],line [106496,3791769665],line [4162],line [102400,3791732802],line [8259],line [98304,3791704131],line [3791761472,66],line [4160,4328587330],line [3791765569,4163],line [12353,4328558659],line [3791728706,67]]

theorem a16 : Numbered s 16 34 74 u16 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b16 : Port .grid .large prior GridLarge.root 16 .y .large nextId s 16 34 74 u16 :=
  ⟨Index.same (Index.words .grid .large) (Index.words .y .large) (by decide +kernel),a16⟩

def block0100 : Pocket.Fast.Batch :=
  u16

theorem proof0100 : Port .grid .large prior GridLarge.root 16 .y .large nextId s 16 34 74 block0100 := by
  unfold block0100
  with_reducible_and_instances exact b16

#print axioms proof0100
end Erdos1020.Stamp.YLarge
