import Erdos1020General.StampGridMediumBase

/-! Generated row data for grid-medium. -/
namespace Erdos1020.Stamp.GridMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 34 rows, 74 entries and 1070 terms before sharing.

def u16 : Pocket.Fast.Batch := [line [3758198836],line [3758194740,3791732789],line [12341,3791732790],line [3825377332],line [3859935232,3892531246,3926261812],line [3960012800,3993497652,4026581047],line [4060430388,8245],line [3859931136,3892527150,3791728693],line [3960008704,4093698101,3791659064],line [4060426292,8246],line [3859927040,3892523054,3791728694],line [3960004608,4093681718,3791691833],line [3926065207,53306],line [118788,4127567927,3791941690],line [4160860219,4194328637,4228149300,3758125116,4261515317,3926192186],line [4294991924,3758121020,2415947829,3926188090],line [3960000512,3993493556,3926183994],line [49214],line [98304,3791966270],line [41023],line [94208,3791929407],line [8256],line [90112,3791757376],line [12353],line [86016,3791806529],line [4162],line [81920,3791720514],line [8259],line [77824,3791712323],line [3791753280,66],line [4160,4328575042],line [3791802433,4163],line [8257,4328570947],line [3791716418,67]]

theorem a16 : Numbered s 16 34 74 u16 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b16 : Port .corner .medium prior CornerMedium.root 16 .grid .medium nextId s 16 34 74 u16 :=
  ⟨Index.same (Index.words .corner .medium) (Index.words .grid .medium) (by decide +kernel),a16⟩

def block0100 : Pocket.Fast.Batch :=
  u16

theorem proof0100 : Port .corner .medium prior CornerMedium.root 16 .grid .medium nextId s 16 34 74 block0100 := by
  unfold block0100
  with_reducible_and_instances exact b16

#print axioms proof0100
end Erdos1020.Stamp.GridMedium
