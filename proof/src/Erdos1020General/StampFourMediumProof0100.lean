import Erdos1020General.StampFourMediumBase

/-! Generated row data for four-medium. -/
namespace Erdos1020.Stamp.FourMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

-- 34 rows, 74 entries and 1070 terms before sharing.

def u16 : Pocket.Fast.Batch := [line [3758190644],line [3758186548,3791728693],line [12341,3791732790],line [3825377332],line [3859603456,3892527150,3926265908],line [3959926784,3993493556,4026576951],line [4060426292,8245],line [3859599360,3892523054,3791724597],line [3959922688,4093694005,3791659064],line [4060422196,8246],line [3859595264,3892518958,3791728694],line [3959918592,4093681718,3791691833],line [3926130743,53306],line [114692,4127596599,3791937594],line [4160872507,4194332733,4228124724,3758125116,4261515317,3926204474],line [4294991924,3758121020,2415947829,3926200378],line [3959914496,3993489460,3926196282],line [49214],line [65536,3792007230],line [41023],line [61440,3791949887],line [8256],line [57344,3791761472],line [12353],line [53248,3791806529],line [4162],line [49152,3791716418],line [8259],line [45056,3791712323],line [3791757376,66],line [4160,4328575042],line [3791802433,4163],line [8257,4328570947],line [3791712322,67]]

theorem a16 : Numbered s 16 34 74 u16 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem b16 : Port .corner .medium prior CornerMedium.root 16 .four .medium nextId s 16 34 74 u16 :=
  ⟨Index.same (Index.words .corner .medium) (Index.words .four .medium) (by decide +kernel),a16⟩

def block0100 : Pocket.Fast.Batch :=
  u16

theorem proof0100 : Port .corner .medium prior CornerMedium.root 16 .four .medium nextId s 16 34 74 block0100 := by
  unfold block0100
  with_reducible_and_instances exact b16

#print axioms proof0100
end Erdos1020.Stamp.FourMedium
