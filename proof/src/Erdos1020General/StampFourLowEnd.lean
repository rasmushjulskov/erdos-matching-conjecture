import Erdos1020General.StampFourLowProof0000
import Erdos1020General.StampFourLowProof0100
import Erdos1020General.StampFourLowProof0101
import Erdos1020General.StampFourLowProof0102
import Erdos1020General.StampFourLowProof0103

/-! Generated row data for four-low. -/
namespace Erdos1020.Stamp.FourLow
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def section0 : Pocket.Fast.Batch :=
  block0000

theorem reuse0 : Port .grid .low prior GridLow.root 0 .four .low nextId s 0 16 189 section0 := by
  unfold section0
  with_reducible_and_instances exact proof0000

theorem part0 : Interval .four .low pal s 0 16 189 section0 := Port.done reuse0 GridLow.origin (by decide +kernel)
    (Common.frontAll.exchange (Common.frontAt .grid .low)
      (Common.frontAt .four .low) agree_edges) old fresh

def section1 : Pocket.Fast.Batch :=
  ((block0100 ++ block0101) ++ (block0102 ++ block0103))

theorem reuse1 : Port .grid .low prior GridLow.root 146 .four .low nextId s 16 2046 9283 section1 := by
  unfold section1
  with_reducible_and_instances exact (Port.join (Port.join proof0100 proof0101 rfl rfl) (Port.join proof0102 proof0103 rfl rfl) rfl rfl)

theorem part1 : Interval .four .low pal s 16 2046 9283 section1 := Port.done reuse1 GridLow.origin (by decide +kernel)
    (Common.baseAll.exchange (Common.coreAt .grid .low)
      (Common.coreAt .four .low) agree_centralVars) old fresh

def root : Pocket.Fast.Batch :=
  (section0 ++ section1)

theorem accounts : Interval .four .low pal s 0 2062 9472 root := by
  unfold root
  with_reducible_and_instances exact (Interval.join part0 part1 rfl)

theorem aligned : Aligned .four .low t := Interval.finish accounts nrows ncells

theorem shared : Atlas.Shared .four .low t := Atlas.share accounts nrows ncells

#print axioms accounts
#print axioms aligned
#print axioms shared
end Erdos1020.Stamp.FourLow
