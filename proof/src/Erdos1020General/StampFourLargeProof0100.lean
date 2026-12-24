import Erdos1020General.StampFourLargeBase

/-! Generated row data for four-large. -/
namespace Erdos1020.Stamp.FourLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 34 rows, 74 entries and 1070 terms before sharing.

def u16 : Pocket.Fast.Batch := [line [3758207028],line [3758202932,3791724597],line [12341,3791720502],line [3825401908],line [3859623936,3892535342,3926290484],line [3959971840,3993485364,4026581047],line [4060446772,8245],line [3859619840,3892531246,3791720501],line [3959967744,4093694005,3791659064],line [4060442676,12342],line [3859615744,3892527150,3791716406],line [3959963648,4093681718,3791687737],line [3926204471,53306],line [126980,4127600695,3791949882],line [4160880699,4194332733,4228141108,3758125116,4261519413,3926216762],line [4295000116,3758121020,2415947829,3926212666],line [3959959552,3993481268,3926208570],line [57406],line [86016,3792023614],line [45119],line [81920,3792007231],line [8256],line [77824,3791769664],line [16449],line [73728,3791769665],line [4162],line [69632,3791732802],line [8259],line [65536,3791708227],line [3791765568,66],line [4160,4328587330],line [3791765569,4163],line [12353,4328558659],line [3791728706,67]]

theorem a16 : Numbered s 16 34 74 u16 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b16 : Port .grid .large prior GridLarge.root 16 .four .large nextId s 16 34 74 u16 :=
  ⟨Index.same (Index.words .grid .large) (Index.words .four .large) (by decide +kernel),a16⟩

def block0100 : Pocket.Fast.Batch :=
  u16

theorem proof0100 : Port .grid .large prior GridLarge.root 16 .four .large nextId s 16 34 74 block0100 := by
  unfold block0100
  with_reducible_and_instances exact b16

#print axioms proof0100
end Erdos1020.Stamp.FourLarge
