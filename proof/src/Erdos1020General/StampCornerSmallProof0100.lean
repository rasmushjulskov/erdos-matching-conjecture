import Erdos1020General.StampCornerSmallBase

/-! Generated row data for corner-small. -/
namespace Erdos1020.Stamp.CornerSmall
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 34 rows, 74 entries and 1070 terms before sharing.

def u16 : Pocket.Fast.Batch := [line [3758194740],line [3758190644,3791728693],line [12341,3791732790],line [3825377332],line [3859914752,3892523054,3926249524],line [3960000512,3993493556,4026630199],line [4060414004,8245],line [3859910656,3892518958,3791724597],line [3959996416,4093694005,3791659064],line [4060409908,8246],line [3859906560,3892514862,3791728694],line [3959992320,4093681718,3791691833],line [3926110263,53306],line [118788,4127559735,3791925306],line [4160872507,4194332733,4228124724,3758125116,4261515317,3926192186],line [4294991924,3758121020,2415947829,3926188090],line [3959988224,3993489460,3926183994],line [49214],line [98304,3792007230],line [41023],line [94208,3791953983],line [8256],line [90112,3791765568],line [12353],line [86016,3791810625],line [4162],line [81920,3791716418],line [8259],line [77824,3791712323],line [3791761472,66],line [4160,4328575042],line [3791806529,4163],line [8257,4328570947],line [3791712322,67]]

theorem a16 : Numbered s 16 34 74 u16 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b16 : Port .grid .small prior GridSmall.root 16 .corner .small nextId s 16 34 74 u16 :=
  ⟨Index.same (Index.words .grid .small) (Index.words .corner .small) (by decide +kernel),a16⟩

def block0100 : Pocket.Fast.Batch :=
  u16

theorem proof0100 : Port .grid .small prior GridSmall.root 16 .corner .small nextId s 16 34 74 block0100 := by
  unfold block0100
  with_reducible_and_instances exact b16

#print axioms proof0100
end Erdos1020.Stamp.CornerSmall
