import Erdos1020General.StampCornerLargeBase

/-! Generated row data for corner-large. -/
namespace Erdos1020.Stamp.CornerLarge
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 34 rows, 74 entries and 1070 terms before sharing.

def u16 : Pocket.Fast.Batch := [line [3758215220],line [3758211124,3791724597],line [12341,3791720502],line [3825434676],line [3860123648,3892527150,3926290484],line [3960242176,3993485364,4026585143],line [4060442676,8245],line [3860119552,3892523054,3791720501],line [3960238080,4093694005,3791659064],line [4060438580,12342],line [3860115456,3892518958,3791716406],line [3960233984,4093681718,3791687737],line [3926188087,53306],line [131076,4127588407,3791958074],line [4160897083,4194332733,4228145204,3758125116,4261519413,3926229050],line [4295000116,3758121020,2415947829,3926224954],line [3960229888,3993481268,3926220858],line [57406],line [118784,3792023614],line [45119],line [114688,3792007231],line [8256],line [110592,3791769664],line [16449],line [106496,3791773761],line [4162],line [102400,3791736898],line [8259],line [98304,3791704131],line [3791765568,66],line [4160,4328587330],line [3791769665,4163],line [12353,4328558659],line [3791732802,67]]

theorem a16 : Numbered s 16 34 74 u16 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b16 : Port .grid .large prior GridLarge.root 16 .corner .large nextId s 16 34 74 u16 :=
  ⟨Index.same (Index.words .grid .large) (Index.words .corner .large) (by decide +kernel),a16⟩

def block0100 : Pocket.Fast.Batch :=
  u16

theorem proof0100 : Port .grid .large prior GridLarge.root 16 .corner .large nextId s 16 34 74 block0100 := by
  unfold block0100
  with_reducible_and_instances exact b16

#print axioms proof0100
end Erdos1020.Stamp.CornerLarge
