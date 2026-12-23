import Erdos1020General.StampCornerLowProof0000
import Erdos1020General.StampCornerLowProof0100
import Erdos1020General.StampCornerLowProof0200
import Erdos1020General.StampCornerLowProof0201
import Erdos1020General.StampCornerLowProof0202
import Erdos1020General.StampCornerLowProof0203
import Erdos1020General.StampCornerLowProof0300

/-! Generated row data for corner-low. -/
namespace Erdos1020.Stamp.CornerLow
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def section0 : Pocket.Fast.Batch :=
  block0000

theorem reuse0 : Port .grid .low prior GridLow.root 0 .corner .low nextId s 0 16 189 section0 := by
  unfold section0
  with_reducible_and_instances exact proof0000

theorem part0 : Interval .corner .low pal s 0 16 189 section0 := Port.done reuse0 GridLow.origin (by decide +kernel)
    (Common.frontAll.exchange (Common.frontAt .grid .low)
      (Common.frontAt .corner .low) agree_edges) old fresh

def section1 : Pocket.Fast.Batch :=
  block0100

theorem part1 : Interval .corner .low pal s 16 130 260 section1 := by
  unfold section1
  with_reducible_and_instances exact proof0100

def section2 : Pocket.Fast.Batch :=
  ((block0200 ++ block0201) ++ (block0202 ++ block0203))

theorem reuse2 : Port .grid .low prior GridLow.root 146 .corner .low nextId s 146 2028 9241 section2 := by
  unfold section2
  with_reducible_and_instances exact (Port.join (Port.join proof0200 proof0201 rfl rfl) (Port.join proof0202 proof0203 rfl rfl) rfl rfl)

theorem part2 : Interval .corner .low pal s 146 2028 9241 section2 := Port.done reuse2 GridLow.origin (by decide +kernel)
    (Common.baseCore.exchange (Common.coreAt .grid .low)
      (Common.coreAt .corner .low) agree_edges) old fresh

def section3 : Pocket.Fast.Batch :=
  block0300

theorem part3 : Interval .corner .low pal s 2174 18 42 section3 := by
  unfold section3
  with_reducible_and_instances exact proof0300

def root : Pocket.Fast.Batch :=
  ((section0 ++ section1) ++ (section2 ++ section3))

theorem accounts : Interval .corner .low pal s 0 2192 9732 root := by
  unfold root
  with_reducible_and_instances exact (Interval.join (Interval.join part0 part1 rfl) (Interval.join part2 part3 rfl) rfl)

theorem aligned : Aligned .corner .low t := Interval.finish accounts nrows ncells

theorem shared : Atlas.Shared .corner .low t := Atlas.share accounts nrows ncells

#print axioms accounts
#print axioms aligned
#print axioms shared
end Erdos1020.Stamp.CornerLow
